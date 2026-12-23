import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Detection
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.SchurBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Pieces

/-!
# The Schur basis for several edges

The products of Schur classes of strands of several edges of a web are classes on the quotient stack
of the web. Cut some indices off one strand on each of these edges. Then the classes on the quotient
stack of the new web are free over those of the old one, and the products of the Schur classes of
the partitions in rectangles are a basis.

## Main definitions

* `WebsterWilliamson.Web.schurClasses`: the products of Schur classes.

## Main results

* `WebsterWilliamson.Web.pull_schurClasses`: they are natural.
* `WebsterWilliamson.Web.product_schurClasses`: one strand can be taken out of a product.
* `WebsterWilliamson.Web.Hom.Cuts.bijective_sum_schurClasses`: the Schur basis.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology JacobiTrudi
open MvPolynomial (X rename)

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack Charts

/-- A basis stays one under an isomorphism and another indexing. -/
theorem bijective_sum_of_equiv {R M₀ M M' B B' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [Fintype B] [Fintype B'] (E : B ≃ B') {a : B → M₀ → M}
    {a' : B' → M₀ → M'} {α : M →ₗ[R] M'} (hα : Function.Bijective α)
    (h : ∀ b y, α (a b y) = a' (E b) y)
    (ha : Function.Bijective fun y : B' → M₀ ↦ ∑ i, a' i (y i)) :
    Function.Bijective fun y : B → M₀ ↦ ∑ i, a i (y i) := by
  refine (Function.Bijective.of_comp_iff' hα _).1 ?_
  refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr
    (ha.comp (E.arrowCongr (.refl M₀)).bijective)
  simp [← E.sum_comp, h]

variable {N : ℕ} {W W' V : Web N}

theorem cuts_fromRefined (D : W.Edge → Set (Fin N)) : (W.fromRefined D).Cuts D where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq_iff y _ _ := refinedBlocks_eq_iff (W.edge y) (D y)

/-- The strands can be cut one after the other. -/
theorem Hom.Cuts.exists_cuts {f : W'.Hom W} {D : W.Edge → Set (Fin N)} (h : f.Cuts D)
    {D₁ D₂ : W.Edge → Set (Fin N)} (hD : ∀ y, D₁ y = ∅ ∧ D₂ y = D y ∨ D₁ y = D y ∧ D₂ y = ∅) :
    ∃ (W₁ : Web N) (f₁ : W₁.Hom W) (g : W'.Hom W₁), f₁.comp g = f ∧ f₁.Cuts D₁ ∧
      ∀ D' : W₁.Edge → Set (Fin N), (∀ y, D' (f₁.edge y) = D₂ y) → g.Cuts D' := by
  have key (y : W.Edge) (i j : Fin N) : (i ∈ D y ↔ j ∈ D y) ↔
      (i ∈ D₁ y ↔ j ∈ D₁ y) ∧ (i ∈ D₂ y ↔ j ∈ D₂ y) := by
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := hD y <;> simp [h₁, h₂]
  refine ⟨W.refined D₁, W.fromRefined D₁, ⟨f.vertex, f.edge, f.left_vertex, f.right_vertex,
    f.vertex_eq, fun y i j hij ↦ ?_⟩, rfl, cuts_fromRefined D₁, fun D' hD' ↦
      ⟨h.bijective_vertex, h.bijective_edge, h.vertex_eq, fun y i j ↦ ?_⟩⟩
  · have := (h.edge_eq_iff y i j).1 hij
    exact (refinedBlocks_eq_iff _ _).2 ⟨this.1, ((key y i j).1 this.2).1⟩
  · rw [show D' y = D₂ y from hD' y]
    exact (h.edge_eq_iff y i j).trans ((and_congr_right' (key y i j)).trans
      (and_assoc.symm.trans (and_congr_left' (refinedBlocks_eq_iff _ _).symm)))

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {ι : Type} {n l : ι → ℕ}

section

variable (b : ∀ t, Fin (l t) → ℕ)

variable (ℓ n) in
/-- A product of Schur polynomials in different sets of variables. -/
def schurProd (s : Finset ι) : MvPolynomial (Σ t, Fin (n t)) ℤ_[ℓ] :=
  ∏ t ∈ s, rename (Sigma.mk t) (jtDet (completeHom X) (b t))

theorem isHomogeneous_schurProd (s : Finset ι) :
    (schurProd ℓ n b s).IsHomogeneous (∑ t ∈ s, ∑ i, b t i) :=
  .prod _ _ _ fun t _ ↦ (Schur.isHomogeneous_jtDet _ (b t)).rename_isHomogeneous

/-- One set of variables can be taken out of a product of Schur polynomials. -/
theorem eval_schurProd [Fintype ι] [DecidableEq ι] {S : QuotientStack k}
    (χ : (Σ t, Fin (n t)) → Character S) (t : ι)
    {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (y : Classes P) :
    c.eval χ (schurProd ℓ n b Finset.univ) y = c.eval (fun a ↦ χ ⟨a.1, a.2⟩)
      (schurProd ℓ (fun s : {s // s ≠ t} ↦ n s) (fun s ↦ b s) Finset.univ)
        (c.eval (χ ∘ Sigma.mk t) (jtDet (completeHom X) (b t)) y) := by
  have h : schurProd ℓ n b Finset.univ = rename (fun a ↦ ⟨a.1, a.2⟩)
      (schurProd ℓ (fun s : {s // s ≠ t} ↦ n s) (fun s ↦ b s) Finset.univ) *
        rename (Sigma.mk t) (jtDet (completeHom X) (b t)) := by
    rw [schurProd, Fintype.prod_eq_mul_prod_subtype_ne _ t, mul_comm, schurProd, map_prod]
    simp only [MvPolynomial.rename_rename]
    rfl
  rw [h, map_mul, Module.End.mul_apply, c.eval_rename, c.eval_rename]
  rfl

end

variable {x : ι → W.Edge} {e : ∀ t, Fin (n t) ↪ Fin N} (he : ∀ t, W.IsUnion (x t) (e t))
  (b : ∀ t, Fin (l t) → ℕ)

include he in
/-- Products of Schur polynomials in Chern classes come from the strands. -/
theorem exists_schurClasses (s : Finset ι) {d : ℕ} (hd : ∑ t ∈ s, ∑ i, b t i = d) :
    ∃ z : TwistClasses F ℓ (W.stack k) d, ∀ {V : Web N} {g : V.Hom W} (hg : (g.map k).IsSmooth)
      (h : V.Splits (fun a : Σ t, Fin (n t) ↦ g.edge (x a.1)) fun a ↦ e a.1 a.2),
      z.pull @hg = c.value (h.character k) d (schurProd ℓ n b s) := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    obtain rfl := hd
    refine ⟨c.value (ι := Empty) nofun 0 1, fun {V g} hg h ↦ ?_⟩
    refine (c.pull_value (χ := nofun) (MvPolynomial.isHomogeneous_one ..) @hg nofun).trans ?_
    funext b b' hb
    simp only [ChernClasses.value, schurProd, Finset.prod_empty, map_one]
    rfl
  | insert t s ht ih =>
    obtain ⟨z, hz⟩ := ih rfl
    rw [Finset.sum_insert ht] at hd
    subst hd
    refine ⟨(W.schurClass c (he t) (b t)).mul z, fun {V g} hg h ↦ ?_⟩
    have h' : schurProd ℓ n b (insert t s) =
        rename (Sigma.mk t) (jtDet (completeHom X) (b t)) * schurProd ℓ n b s :=
      Finset.prod_insert ht
    rw [TwistClasses.pull_mul, hz @hg h,
      pull_schurClass c (he t) (b t) @hg (isUnion_of_split fun j ↦ h ⟨t, j⟩),
      schurClass_eq_value, h', c.value_mul _
        (Schur.isHomogeneous_jtDet _ (b t)).rename_isHomogeneous (isHomogeneous_schurProd b s)]
    refine congrArg (TwistClasses.mul · _) ?_
    funext b b' hb
    simp only [ChernClasses.value, c.eval_rename]
    rfl

variable [Fintype ι]

/-- The products of Schur classes of strands of several edges. -/
def schurClasses : TwistClasses F ℓ (W.stack k) (∑ t, ∑ i, b t i) :=
  (exists_schurClasses c he b Finset.univ rfl).choose

/-- Where the indices are split off, the products of Schur classes are the products of the Schur
functions of their Chern classes. -/
theorem pull_schurClasses_eq_value {g : V.Hom W} (hg : (g.map k).IsSmooth)
    (h : V.Splits (fun a : Σ t, Fin (n t) ↦ g.edge (x a.1)) fun a ↦ e a.1 a.2) :
    (schurClasses c he b).pull @hg = c.value (h.character k) _ (schurProd ℓ n b Finset.univ) :=
  (exists_schurClasses c he b Finset.univ rfl).choose_spec @hg h

/-- The products of Schur classes are natural. -/
theorem pull_schurClasses {f : W'.Hom W} (hf : (f.map k).IsSmooth)
    (he' : ∀ t, W'.IsUnion (f.edge (x t)) (e t)) :
    (schurClasses c he b).pull @hf = schurClasses c he' b := by
  obtain ⟨V, g, hg, hi, hs⟩ := exists_flags k F ℓ c (fun a : Σ t, Fin (n t) ↦ f.edge (x a.1))
    fun a ↦ e a.1 a.2
  have hfg : ((f.comp g).map k).IsSmooth := Hom.isSmooth_comp @hf @hg
  refine TwistClasses.eq_of_pull_eq @hg (hi @hg) ?_
  rw [TwistClasses.pull_pull @hg @hf @hfg (Hom.map_comp ..),
    pull_schurClasses_eq_value c he' b @hg hs]
  exact pull_schurClasses_eq_value c he b @hfg hs

/-- A strand can be taken out of a product of Schur classes. -/
theorem product_schurClasses [DecidableEq ι] (t : ι)
    {P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])} (y : Classes P) :
    Classes.product (schurClasses c he b) y = Classes.product
      (schurClasses c (fun s : {s // s ≠ t} ↦ he s) fun s ↦ b s)
        (Classes.product (W.schurClass c (he t) (b t)) y) := by
  obtain ⟨V, g, hg, hi, hs⟩ := exists_flags k F ℓ c (fun a : Σ t, Fin (n t) ↦ x a.1)
    fun a ↦ e a.1 a.2
  have hs' : V.Splits (fun a : Σ s : {s // s ≠ t}, Fin (n s) ↦ g.edge (x a.1)) fun a ↦ e a.1 a.2 :=
    fun a ↦ hs ⟨a.1, a.2⟩
  refine hi @hg P ?_
  rw [c.pull_product_eq_eval (isHomogeneous_schurProd b _) @hg
      (pull_schurClasses_eq_value c he b @hg hs), eval_schurProd c b _ t,
    c.pull_product_eq_eval (isHomogeneous_schurProd _ _) @hg
      (pull_schurClasses_eq_value c (fun s : {s // s ≠ t} ↦ he s) (fun s ↦ b s) @hg hs'),
    c.pull_product_eq_eval (Schur.isHomogeneous_jtDet _ (b t)) @hg
      ((pull_schurClass c (he t) (b t) @hg (isUnion_of_split fun j ↦ hs ⟨t, j⟩)).trans
        (schurClass_eq_value ..))]
  rfl

/-- The partitions in the rectangles with `n t` rows and `r t - n t` columns. -/
abbrev Rectangles (n r : ι → ℕ) : Type :=
  ∀ t, {b : Fin (n t) → Fin (r t - n t + 1) // Antitone b}

/-- The basis for several edges, for endomorphisms that are products of Schur functions where the
indices are split off. -/
theorem Hom.Cuts.bijective_sum_of_pull_eq [DecidableEq ι] {m : ℕ} (hm : Fintype.card ι = m)
    {f : W'.Hom W} {D : W.Edge → Set (Fin N)} (h : f.Cuts D) (hf : (f.map k).IsSmooth)
    (hx : Function.Injective x) (hD : ∀ y, D y = {q | ∃ t, x t = y ∧ q ∈ Set.range (e t)})
    (hs : ∀ t i j, W.edge (x t) (e t i) = W.edge (x t) (e t j)) {r : ι → ℕ} (hn : ∀ t, n t ≤ r t)
    (hr : ∀ t i, Fintype.card {q // W.edge (x t) q = W.edge (x t) (e t i)} = r t)
    (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ]))
    {T : Rectangles n r → Module.End ℤ_[ℓ] (Classes ((inverseImage hf ℤ_[ℓ]).obj Y))}
    (hT : ∀ b z {V : Web N} {g : V.Hom W'} (hg : (g.map k).IsSmooth)
      (h : V.Splits (fun a : Σ t, Fin (n t) ↦ g.edge (f.edge (x a.1))) fun a ↦ e a.1 a.2),
      Classes.pull @hg _ (T b z) = c.eval (h.character k)
        (schurProd ℓ n (fun t ↦ Fin.val ∘ (b t).1) Finset.univ) (Classes.pull @hg _ z)) :
    Function.Bijective fun y : Rectangles n r → Classes Y ↦
      ∑ b, T b (Classes.pull @hf Y (y b)) := by
  induction m generalizing ι W with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hm
    have hE := (f.isEquivalence_map_of_bijective k h.bijective_vertex h.bijective_edge h.vertex_eq
      fun y i j hij ↦ (h.edge_eq_iff y i j).2 ⟨hij, by simp [hD]⟩).isAffineBundle
    have key (b : Rectangles n r) (z : Classes ((inverseImage hf ℤ_[ℓ]).obj Y)) : T b z = z := by
      obtain ⟨V, g, hg, hi, hV⟩ := exists_flags k F ℓ c
        (fun a : Σ t, Fin (n t) ↦ f.edge (x a.1)) fun a ↦ e a.1 a.2
      refine hi @hg _ ?_
      rw [hT b z @hg hV, schurProd, Finset.univ_eq_empty, Finset.prod_empty, map_one]
      rfl
    refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr
      ((Classes.bijective_pull hE Y).comp (Equiv.funUnique (Rectangles n r) (Classes Y)).bijective)
    rw [Fintype.sum_unique, key]
    rfl
  | succ m ih =>
    obtain ⟨t⟩ : Nonempty ι := Fintype.card_pos_iff.1 (hm ▸ m.succ_pos)
    obtain ⟨W₁, f₁, g, rfl, h₁, h₂⟩ := h.exists_cuts
      (D₁ := fun y ↦ {q | x t = y ∧ q ∈ Set.range (e t)})
      (D₂ := fun y ↦ {q | ∃ s : {s // s ≠ t}, x s = y ∧ q ∈ Set.range (e s)}) fun y ↦ by
        by_cases hy : x t = y
        · subst hy
          exact .inr ⟨by ext; simp [hD, hx.eq_iff], by ext; simp +contextual [hx.eq_iff]⟩
        · refine .inl ⟨by simp [hy], ?_⟩
          ext q
          simp only [hD]
          exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨⟨s, fun h ↦ hy (h ▸ hs.1)⟩, hs⟩⟩
    have hg := h₂ (fun y ↦ {q | ∃ s : {s // s ≠ t}, f₁.edge (x s) = y ∧ q ∈ Set.range (e s)})
      fun y ↦ by simp only [h₁.bijective_edge.1.eq_iff]
    have hf₁ : (f₁.map k).IsSmooth := h₁.isSmooth k
    have hgs : (g.map k).IsSmooth := hg.isSmooth k
    have he' (s : ι) : W'.IsUnion (g.edge (f₁.edge (x s))) (e s) :=
      h.isUnion (by ext; simp [hD, hx.eq_iff])
    have hed (s : {s // s ≠ t}) (i : Fin (n s)) (q : Fin N) :
        W₁.edge (f₁.edge (x s)) q = W₁.edge (f₁.edge (x s)) (e s i) ↔
          W.edge (x s) q = W.edge (x s) (e s i) :=
      (h₁.edge_eq_iff ..).trans (by simp [hx.ne s.2.symm])
    choose z' hz' using fun b' : Rectangles (fun s : {s // s ≠ t} ↦ n s) (fun s ↦ r s) ↦
      exists_schurClasses c (fun s : {s // s ≠ t} ↦ he' s) (fun s ↦ Fin.val ∘ (b' s).1)
        Finset.univ rfl
    have hb₁ := h₁.bijective_sum_schurClass c (x := x t) (e := e t) (by ext; simp)
      (fun y hy ↦ by simp [hy.symm]) @hf₁ (hs t) (hn t) (hr t) Y
    have hb₂ := ih (n := fun s : {s // s ≠ t} ↦ n s) (e := fun s ↦ e s) (by simp [hm]) hg @hgs
      (fun s s' hss ↦ Subtype.ext (hx (h₁.bijective_edge.1 hss))) (fun y ↦ rfl)
      (fun s i j ↦ (hed s j _).2 (hs s i j)) (r := fun s ↦ r s) (fun s ↦ hn s)
      (fun s i ↦ by simp only [hed, hr]) ((inverseImage hf₁ ℤ_[ℓ]).obj Y)
      (T := fun b' ↦ Classes.product (z' b'))
      fun b' z V g' hg' hs' ↦ c.pull_product_eq_eval (isHomogeneous_schurProd ..) @hg'
        (hz' b' @hg' hs') z
    have hb₃ := bijective_sum_prod
      (a' := fun b ↦ Classes.product (W'.schurClass c (he' t) (Fin.val ∘ b.1)))
      (fun b z ↦ by rw [Classes.pull_product, pull_schurClass c _ _ @hgs (he' t)]) hb₁ hb₂
    obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hgs @hf₁ @hf rfl Y
    let E : Rectangles n r ≃ {b : Fin (n t) → Fin (r t - n t + 1) // Antitone b} ×
        Rectangles (fun s : {s // s ≠ t} ↦ n s) (fun s ↦ r s) :=
      Equiv.piSplitAt t _
    have key (b : Rectangles n r) (z : Classes ((inverseImage hf ℤ_[ℓ]).obj Y)) :
        T b z = Classes.product (z' (E b).2)
          (Classes.product (W'.schurClass c (he' t) (Fin.val ∘ (E b).1.1)) z) := by
      obtain ⟨V, g', hg', hi, hV⟩ := exists_flags k F ℓ c
        (fun a : Σ t, Fin (n t) ↦ g.edge (f₁.edge (x a.1))) fun a ↦ e a.1 a.2
      refine hi @hg' _ ?_
      rw [hT b z @hg' hV, eval_schurProd c _ _ t,
        c.pull_product_eq_eval (isHomogeneous_schurProd ..) @hg'
          (hz' (E b).2 @hg' fun a ↦ hV ⟨a.1, a.2⟩),
        c.pull_product_eq_eval (Schur.isHomogeneous_jtDet ..) @hg'
          ((pull_schurClass c (he' t) _ @hg' (isUnion_of_split fun j ↦ hV ⟨t, j⟩)).trans
            (schurClass_eq_value ..))]
      rfl
    refine bijective_sum_of_equiv E (a := fun b y ↦ T b (Classes.pull @hf Y y))
      (a' := fun i y ↦ Classes.product (z' i.2) (Classes.product (W'.schurClass c (he' t)
        (Fin.val ∘ i.1.1)) (Classes.pull @hgs _ (Classes.pull @hf₁ Y y))))
      (Classes.bijective_comap α.hom) (fun b y ↦ ?_) hb₃
    rw [hα, key, Classes.comap_product, Classes.comap_product]

/-- **The Schur basis for several edges.** If `n t` indices are cut off a strand of colour `r t` on
the edge `x t`, then the products of the Schur classes of the partitions with `n t` parts up to
`r t - n t` are a basis. -/
theorem Hom.Cuts.bijective_sum_schurClasses [DecidableEq ι] {f : W'.Hom W}
    {D : W.Edge → Set (Fin N)} (h : f.Cuts D) (hf : (f.map k).IsSmooth) (hx : Function.Injective x)
    (hD : ∀ y, D y = {q | ∃ t, x t = y ∧ q ∈ Set.range (e t)})
    (hs : ∀ t i j, W.edge (x t) (e t i) = W.edge (x t) (e t j)) {r : ι → ℕ} (hn : ∀ t, n t ≤ r t)
    (hr : ∀ t i, Fintype.card {q // W.edge (x t) q = W.edge (x t) (e t i)} = r t)
    (he' : ∀ t, W'.IsUnion (f.edge (x t)) (e t))
    (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun y : Rectangles n r → Classes Y ↦
      ∑ b, Classes.product (schurClasses c he' fun t ↦ Fin.val ∘ (b t).1)
        (Classes.pull @hf Y (y b)) :=
  h.bijective_sum_of_pull_eq c rfl @hf hx hD hs hn hr Y
    (T := fun b ↦ Classes.product (schurClasses c he' fun t ↦ Fin.val ∘ (b t).1))
    fun _ z _ _ hg h ↦ c.pull_product_eq_eval (isHomogeneous_schurProd ..) @hg
      (pull_schurClasses_eq_value c he' _ @hg h) z

end WebsterWilliamson.Web
