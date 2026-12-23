import Canon.Lemmas.InfinityCat.CylinderExtension
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.SliceLifting
import Mathlib.Logic.Small.Set

/-!
# Small families of extensions up to homotopy

Let `A` be a simplicial subset of `B` with all its vertices.  For maps to a quasicategory the
relation of homotopy relative to `A` is an equivalence relation.  We say that a map on `A` has
small extensions when a small set of extensions to `B` meets every class of this relation, and
compare these sets of classes at the two ends of a cylinder on `A`.

## Main definitions and results

* `InfinityCat.RelHomotopic A f g`: a homotopy from `f` to `g` that is constant on `A`.
* `InfinityCat.HasSmallExtensions A a`: a small set of extensions of `a` meets every class.
* `InfinityCat.HasSmallFillers X`: this holds for the boundary of every simplex of positive
  dimension.
* `InfinityCat.exists_square_zero`, `InfinityCat.exists_square_one`: filling a square of
  homotopies from one of its sides.
* `InfinityCat.HasSmallExtensions.of_cylinder`: small extensions at the second end of a cylinder
  on `A` give small extensions at its first end.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y B B' : SSet.{u}}

/-- The maps `f` and `g` on `B` are homotopic relative to `A`: there is a homotopy from `f` to
`g` that is constant on `A`. -/
def RelHomotopic (A : B.Subcomplex) (f g : B ⟶ X) : Prop :=
  ∃ H : B ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧
    (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f

/-- A `w`-small set of extensions of `a` to `B` meets every class of extensions under homotopy
relative to `A`. -/
def HasSmallExtensions (A : B.Subcomplex) (a : (A : SSet.{u}) ⟶ X) : Prop :=
  ∃ R : Set (B ⟶ X), Small.{w} R ∧ (∀ r ∈ R, A.ι ≫ r = a) ∧
    ∀ f : B ⟶ X, A.ι ≫ f = a → ∃ r ∈ R, RelHomotopic A f r

/-- Every map of the boundary of a simplex of positive dimension has a `w`-small set of fillers
that meets every class of fillers under homotopy relative to the boundary. -/
def HasSmallFillers (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
    HasSmallExtensions.{w} (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex) σ

/-- The edge of a homotopy over a vertex. -/
noncomputable def homotopyTrace (H : B ⊗ Δ[1] ⟶ X) (b : B _⦋0⦌) : X _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ H)

/-- The edge of a restricted homotopy. -/
theorem homotopyTrace_whiskerRight (i : B' ⟶ B) (H : B ⊗ Δ[1] ⟶ X) (b : B' _⦋0⦌) :
    homotopyTrace ((i ▷ Δ[1]) ≫ H) b = homotopyTrace H (i.app _ b) := by
  rw [homotopyTrace, homotopyTrace, lift_whiskerRight_assoc, const_comp]

/-- The edge of a constant homotopy is degenerate. -/
theorem homotopyTrace_fst (f : B ⟶ X) (b : B _⦋0⦌) :
    homotopyTrace (fst B Δ[1] ≫ f) b = X.σ 0 (f.app _ b) :=
  component_fst_comp f b

/-- A homotopy relative to `A` has degenerate edges at the vertices of `A`. -/
theorem homotopyTrace_of_rel {A : B.Subcomplex} {f : B ⟶ X} {H : B ⊗ Δ[1] ⟶ X}
    (hH : (A.ι ▷ Δ[1]) ≫ H = fst (A : SSet.{u}) Δ[1] ≫ A.ι ≫ f) {b : B _⦋0⦌}
    (hb : b ∈ A.obj (op ⦋0⦌)) : homotopyTrace H b = X.σ 0 (f.app _ b) :=
  (homotopyTrace_whiskerRight A.ι H ⟨b, hb⟩).symm.trans
    ((congrArg (homotopyTrace · _) hH).trans (homotopyTrace_fst _ _))

namespace RelHomotopic

variable {A : B.Subcomplex} {f g : B ⟶ X}

/-- A map is homotopic to itself relative to any subset. -/
theorem refl (A : B.Subcomplex) (f : B ⟶ X) : RelHomotopic A f f :=
  ⟨fst B Δ[1] ≫ f, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _, whiskerRight_fst_assoc _ _ _⟩

/-- Maps homotopic relative to `A` agree on `A`. -/
theorem comp_eq (h : RelHomotopic A f g) : A.ι ≫ g = A.ι ≫ f := by
  obtain ⟨H, -, h₁, hA⟩ := h
  rw [← h₁, ← ι₁_comp_assoc, hA, ι₁_fst_assoc]

/-- Homotopy relative to `A` is kept by composition. -/
theorem comp (h : RelHomotopic A f g) (k : X ⟶ Y) : RelHomotopic A (f ≫ k) (g ≫ k) := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  refine ⟨H ≫ k, ?_, ?_, ?_⟩
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
  · rw [← Category.assoc, hA, Category.assoc, Category.assoc]

end RelHomotopic

section Square

/-- The first vertex of a simplex of `B ⊗ Δ[1]` outside the union of `A ⊗ Δ[1]` and the ends lies
at the first end, and its last vertex at the second. -/
theorem prod_vertices {A : B.Subcomplex} {n : ℕ} {z : (B ⊗ Δ[1] : SSet.{u}) _⦋n⦌}
    (hz : z ∉ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋n⦌)) :
    z.1 ∉ A.obj (op ⦋n⦌) ∧
      (B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z =
        (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op z.1, stdSimplex.obj₀Equiv.symm 0) ∧
      (B ⊗ Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op z =
        (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op z.1,
          stdSimplex.obj₀Equiv.symm 1) := by
  have hz' := not_or.1 fun e => hz ((Subcomplex.mem_unionProd_iff _ _ z).2 e)
  obtain ⟨i₀, h₀⟩ := not_not.1 hz'.1 (0 : Fin 2)
  obtain ⟨i₁, h₁⟩ := not_not.1 hz'.1 (1 : Fin 2)
  refine ⟨hz'.2, Prod.ext rfl (stdSimplex.ext _ _ fun _ => ?_),
    Prod.ext rfl (stdSimplex.ext _ _ fun _ => ?_)⟩
  · exact le_antisymm (h₀ ▸ (stdSimplex.asOrderHom z.2).monotone (Fin.zero_le i₀))
      (Fin.zero_le _)
  · exact le_antisymm (Fin.le_last _)
      (h₁ ▸ (stdSimplex.asOrderHom z.2).monotone (Fin.le_last i₁))

variable [Quasicategory X]

/-- A homotopy given on a simplicial subset with all the vertices, out of a map on the whole
simplicial set, extends when its edges at the first vertices of new simplices are degenerate. -/
theorem exists_cylinder_zero (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (v : B ⟶ X) (hG : ι₀ ≫ G = A.ι ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) → ∃ z : X _⦋0⦌,
      homotopyTrace G ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩ = X.σ 0 z) :
    ∃ H : B ⊗ Δ[1] ⟶ X, (A.ι ▷ Δ[1]) ≫ H = G ∧ ι₀ ≫ H = v := by
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero A hA
    (lift (snd Δ[1] (A : SSet.{u})) (fst Δ[1] (A : SSet.{u})) ≫ G) v
    (by rw [comp_lift_assoc, lift_snd, lift_fst, ← hG]; rfl) fun n b _ hb => by
      obtain ⟨z, hz⟩ := hedge n b hb
      refine ⟨z, Eq.trans ?_ hz⟩
      rw [comp_lift_assoc, lift_snd, lift_fst]
      rfl
  refine ⟨lift (snd B Δ[1]) (fst B Δ[1]) ≫ l, ?_, ?_⟩
  · have h := congrArg (lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1]) ≫ ·) hl
    simpa only [← Category.assoc, lift_whiskerLeft, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      whiskerRight_fst, whiskerRight_snd, Category.id_comp] using h
  · rw [comp_lift_assoc, ι₀_snd, ι₀_fst]
    exact hl₀

/-- A homotopy given on a simplicial subset with all the vertices, to a map on the whole
simplicial set, extends when its edges at the last vertices of new simplices are invertible. -/
theorem exists_cylinder_one (A : B.Subcomplex) (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ X) (v : B ⟶ X) (hG : ι₁ ≫ G = A.ι ≫ v)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) →
      Nonempty (Edge.mk' (homotopyTrace G
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩)).InvStruct) :
    ∃ H : B ⊗ Δ[1] ⟶ X, (A.ι ▷ Δ[1]) ≫ H = G ∧ ι₁ ≫ H = v :=
  exists_cylinder_extension A hA G v hG fun n b _ hb => hedge n b hb

omit [Quasicategory X] in
/-- A degenerate edge is invertible. -/
theorem nonempty_invStruct_of_eq {e : X _⦋1⦌} {z : X _⦋0⦌} (he : e = X.σ 0 z) :
    Nonempty (Edge.mk' e).InvStruct :=
  ⟨(Edge.InvStruct.invStructId z).ofEq he.symm⟩

omit [Quasicategory X] in
/-- The edge of a map glued from a family `G` at a vertex of `A ⊗ Δ[1]` or of an end. -/
theorem homotopyTrace_glue (A : B.Subcomplex)
    (G : ((A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) ⊗ Δ[1] ⟶ X)
    (K : B ⊗ Δ[1] ⟶ X) (i : Fin 2)
    (hK : ∀ d (q : ((A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗
      Δ[1]).obj d), q.1.1.2 = endSimplex d i → G.app d q = K.app d (q.1.1.1, q.2))
    (q : (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌)
    (hq : q.1.2 = stdSimplex.obj₀Equiv.symm i) : homotopyTrace G q = homotopyTrace K q.1.1 :=
  hK _ ((lift (SSet.const q) (𝟙 Δ[1])).app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    (show (Δ[1] : SSet.{u}).map _ q.1.2 = _ by rw [hq]; rfl)

omit [Quasicategory X] in
/-- A family given on `A ⊗ Δ[1]` and homotopies given on the two ends glue. -/
theorem exists_square_boundary (A : B.Subcomplex)
    (GA : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (K₀ K₁ : B ⊗ Δ[1] ⟶ X)
    (h₀ : (ι₀ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₀)
    (h₁ : (ι₁ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₁) :
    ∃ G : ((A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) ⊗ Δ[1] ⟶ X,
      (∀ d q, q.1.1.2 = endSimplex d 0 → G.app d q = K₀.app d (q.1.1.1, q.2)) ∧
      (∀ d q, q.1.1.2 = endSimplex d 1 → G.app d q = K₁.app d (q.1.1.1, q.2)) ∧
      ∀ d q (hq : q.1.1.1 ∈ A.obj d),
        G.app d q = GA.app d ((⟨q.1.1.1, hq⟩, q.1.1.2), q.2) := by
  let S : (B ⊗ Δ[1] : SSet.{u}).Subcomplex := A.preimage (fst B Δ[1])
  let GS : (S : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    lift (lift (fst _ _ ≫ Subcomplex.lift (S.ι ≫ fst B Δ[1]) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2)) (snd _ _)) (fst _ _ ≫ S.ι ≫ snd B Δ[1]) ≫ GA
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S GS K₀ K₁ (by
      ext d ⟨⟨b, t⟩, hb⟩
      exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨b, hb⟩, t)) h₀) (by
      ext d ⟨⟨b, t⟩, hb⟩
      exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨b, hb⟩, t)) h₁)
  let sw : ((A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u})) ⊗ Δ[1] ⟶
      (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (lift (lift (fst _ _ ≫ Subcomplex.ι _ ≫ fst B Δ[1]) (snd _ _))
      (fst _ _ ≫ Subcomplex.ι _ ≫ snd B Δ[1])) (by
      rintro d _ ⟨q, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ q.1.1).1 q.1.2))
  exact ⟨sw ≫ f, fun d q hq => hf₀ d (sw.app d q) hq, fun d q hq => hf₁ d (sw.app d q) hq,
    fun d q hq => hfS d (sw.app d q) hq⟩

/-- A square of homotopies is filled from its first side: given `H` on `B`, homotopies `K₀` and
`K₁` of its ends and a family on `A` compatible with them, with degenerate edges of `K₀` at the
first vertices of new simplices. -/
theorem exists_square_zero (A : B.Subcomplex)
    (GA : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (K₀ K₁ : B ⊗ Δ[1] ⟶ X) (H : B ⊗ Δ[1] ⟶ X)
    (h₀ : (ι₀ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₀)
    (h₁ : (ι₁ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₁) (hHA : ι₀ ≫ GA = (A.ι ▷ Δ[1]) ≫ H)
    (hH₀ : ι₀ ≫ H = ι₀ ≫ K₀) (hH₁ : ι₁ ≫ H = ι₀ ≫ K₁)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) → ∃ z : X _⦋0⦌,
      homotopyTrace K₀ (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b) = X.σ 0 z) :
    ∃ L : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ((A.ι ▷ Δ[1]) ▷ Δ[1]) ≫ L = GA ∧
      (ι₀ ▷ Δ[1]) ≫ L = K₀ ∧ (ι₁ ▷ Δ[1]) ≫ L = K₁ ∧ ι₀ ≫ L = H := by
  obtain ⟨G, hG₀, hG₁, hGA⟩ := exists_square_boundary A GA K₀ K₁ h₀ h₁
  have hU : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      z ∈ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) :=
    fun z => (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hend : ∀ d (b : B.obj d) (i : Fin 2), ((b, endSimplex d i) : (B ⊗ Δ[1]).obj d) ∈
      (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨L, hL, hL₀⟩ := exists_cylinder_zero _ hU G H (by
    ext d ⟨⟨b, t⟩, hbt⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with ht | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (hG₀ d _ rfl).trans
          (congrArg (fun φ : B ⟶ X => φ.app d b) hH₀).symm
      · exact (hG₁ d _ rfl).trans
          (congrArg (fun φ : B ⟶ X => φ.app d b) hH₁).symm
    · exact (hGA d _ hb).trans
        (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨b, hb⟩, t)) hHA))
    fun n z hz => by
      obtain ⟨hb, hv, -⟩ := prod_vertices hz
      obtain ⟨c, hc⟩ := hedge n z.1 hb
      refine ⟨c, ?_⟩
      rw [homotopyTrace_glue A G K₀ 0 hG₀ ⟨_, hU _⟩ (congrArg Prod.snd hv)]
      exact hc
  refine ⟨L, ?_, ?_, ?_, hL₀⟩
  · ext d ⟨⟨a, t⟩, s⟩
    exact (congrArg (fun φ => φ.app d
      (⟨(a.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩, s)) hL).trans
      (hGA d _ a.2)
  · ext d ⟨b, s⟩
    exact (congrArg (fun φ => φ.app d (⟨(b, endSimplex d 0), hend d b 0⟩, s)) hL).trans
      (hG₀ d _ rfl)
  · ext d ⟨b, s⟩
    exact (congrArg (fun φ => φ.app d (⟨(b, endSimplex d 1), hend d b 1⟩, s)) hL).trans
      (hG₁ d _ rfl)

/-- A square of homotopies is filled from its second side: given `H` on `B`, homotopies `K₀` and
`K₁` to its ends and a family on `A` compatible with them, with invertible edges of `K₁` at the
last vertices of new simplices. -/
theorem exists_square_one (A : B.Subcomplex)
    (GA : ((A : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ X) (K₀ K₁ : B ⊗ Δ[1] ⟶ X) (H : B ⊗ Δ[1] ⟶ X)
    (h₀ : (ι₀ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₀)
    (h₁ : (ι₁ ▷ Δ[1]) ≫ GA = (A.ι ▷ Δ[1]) ≫ K₁) (hHA : ι₁ ≫ GA = (A.ι ▷ Δ[1]) ≫ H)
    (hH₀ : ι₀ ≫ H = ι₁ ≫ K₀) (hH₁ : ι₁ ≫ H = ι₁ ≫ K₁)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) →
      Nonempty (Edge.mk' (homotopyTrace K₁
        (B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b))).InvStruct) :
    ∃ L : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ X, ((A.ι ▷ Δ[1]) ▷ Δ[1]) ≫ L = GA ∧
      (ι₀ ▷ Δ[1]) ≫ L = K₀ ∧ (ι₁ ▷ Δ[1]) ≫ L = K₁ ∧ ι₁ ≫ L = H := by
  obtain ⟨G, hG₀, hG₁, hGA⟩ := exists_square_boundary A GA K₀ K₁ h₀ h₁
  have hU : ∀ z : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
      z ∈ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj (op ⦋0⦌) :=
    fun z => (Subcomplex.mem_unionProd_iff _ _ z).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  have hend : ∀ d (b : B.obj d) (i : Fin 2), ((b, endSimplex d i) : (B ⊗ Δ[1]).obj d) ∈
      (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d b i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  obtain ⟨L, hL, hL₁⟩ := exists_cylinder_one _ hU G H (by
    ext d ⟨⟨b, t⟩, hbt⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with ht | hb
    · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · exact (hG₀ d _ rfl).trans
          (congrArg (fun φ : B ⟶ X => φ.app d b) hH₀).symm
      · exact (hG₁ d _ rfl).trans
          (congrArg (fun φ : B ⟶ X => φ.app d b) hH₁).symm
    · exact (hGA d _ hb).trans
        (congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨b, hb⟩, t)) hHA))
    fun n z hz => by
      obtain ⟨hb, -, hv⟩ := prod_vertices hz
      obtain ⟨I⟩ := hedge n z.1 hb
      refine ⟨I.ofEq ?_⟩
      exact (homotopyTrace_glue A G K₁ 1 hG₁ ⟨_, hU _⟩ (congrArg Prod.snd hv)).symm
  refine ⟨L, ?_, ?_, ?_, hL₁⟩
  · ext d ⟨⟨a, t⟩, s⟩
    exact (congrArg (fun φ => φ.app d
      (⟨(a.1, t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩, s)) hL).trans
      (hGA d _ a.2)
  · ext d ⟨b, s⟩
    exact (congrArg (fun φ => φ.app d (⟨(b, endSimplex d 0), hend d b 0⟩, s)) hL).trans
      (hG₀ d _ rfl)
  · ext d ⟨b, s⟩
    exact (congrArg (fun φ => φ.app d (⟨(b, endSimplex d 1), hend d b 1⟩, s)) hL).trans
      (hG₁ d _ rfl)

end Square

namespace RelHomotopic

variable [Quasicategory X] {A : B.Subcomplex} {f g k : B ⟶ X}

/-- Two maps homotopic to a third one relative to `A` are homotopic relative to `A`. -/
theorem euclidean (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (h : RelHomotopic A f g)
    (h' : RelHomotopic A f k) : RelHomotopic A g k := by
  have hg := h.comp_eq
  obtain ⟨H, H₀, H₁, HA⟩ := h
  obtain ⟨K, K₀, K₁, KA⟩ := h'
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_zero A
    (fst _ _ ≫ fst _ _ ≫ A.ι ≫ f) H K (fst B Δ[1] ≫ f)
    (by rw [HA, whiskerRight_fst_assoc, ι₀_fst_assoc])
    (by rw [KA, whiskerRight_fst_assoc, ι₁_fst_assoc])
    (by rw [ι₀_fst_assoc, whiskerRight_fst_assoc]) (by rw [ι₀_fst_assoc, H₀])
    (by rw [ι₁_fst_assoc, K₀]) fun n b _ => ⟨_, homotopyTrace_of_rel HA (hA _)⟩
  refine ⟨ι₁ ≫ L, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hL₀, H₁]
  · rw [← ι₁_comp_assoc, hL₁, K₁]
  · rw [← ι₁_comp_assoc, hLA, ι₁_fst_assoc, hg]

/-- Homotopy relative to `A` is symmetric. -/
theorem symm (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (h : RelHomotopic A f g) :
    RelHomotopic A g f :=
  euclidean hA h (RelHomotopic.refl A f)

/-- Homotopy relative to `A` is transitive. -/
theorem trans (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (h : RelHomotopic A f g)
    (h' : RelHomotopic A g k) : RelHomotopic A f k :=
  euclidean hA (h.symm hA) h'

/-- A homotopy may be changed, without changing it on `A`, so as to end in any map homotopic
to its end relative to `A`. -/
theorem exists_change_end (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (K : B ⊗ Δ[1] ⟶ X)
    (h : RelHomotopic A g (ι₁ ≫ K)) :
    ∃ K' : B ⊗ Δ[1] ⟶ X, (A.ι ▷ Δ[1]) ≫ K' = (A.ι ▷ Δ[1]) ≫ K ∧ ι₀ ≫ K' = ι₀ ≫ K ∧
      ι₁ ≫ K' = g := by
  have hg := h.comp_eq
  obtain ⟨L, L₀, L₁, LA⟩ := h
  obtain ⟨W, hWA, hW₀, hW₁, -⟩ := exists_square_one A (fst _ _ ≫ (A.ι ▷ Δ[1]) ≫ K)
    (fst _ _ ≫ ι₀ ≫ K) L K
    (by rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ι₀_comp_assoc])
    (by rw [whiskerRight_fst_assoc, LA, ← hg, ι₁_comp_assoc])
    (by rw [ι₁_fst_assoc]) (by rw [ι₁_fst_assoc]) L₁.symm
    fun n b _ => nonempty_invStruct_of_eq (homotopyTrace_of_rel LA (hA _))
  refine ⟨ι₀ ≫ W, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hWA, ι₀_fst_assoc]
  · rw [← ι₀_comp_assoc, hW₀, ι₀_fst_assoc]
  · rw [← ι₀_comp_assoc, hW₁, L₀]

end RelHomotopic

namespace HasSmallExtensions

variable {A : B.Subcomplex} {a : (A : SSet.{u}) ⟶ X}

/-- An operation on the extensions of `a` that reflects homotopy carries small extensions
back. -/
theorem of_injective [Quasicategory Y] {A' : B'.Subcomplex} {a' : (A' : SSet.{u}) ⟶ Y}
    (hA' : ∀ b : B' _⦋0⦌, b ∈ A'.obj (op ⦋0⦌)) (h : HasSmallExtensions.{w} A' a')
    (Φ : ∀ f : B ⟶ X, A.ι ≫ f = a → (B' ⟶ Y))
    (hΦ : ∀ f hf, A'.ι ≫ Φ f hf = a')
    (hrefl : ∀ f f' hf hf', RelHomotopic A' (Φ f hf) (Φ f' hf') → RelHomotopic A f f') :
    HasSmallExtensions.{w} A a := by
  obtain ⟨R, hR, -, hcov⟩ := h
  let T : Set R := {r | ∃ f hf, RelHomotopic A' (Φ f hf) r.1}
  refine ⟨Set.range fun r : T => r.2.choose, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact r.2.choose_spec.choose
  · obtain ⟨r, hr, hfr⟩ := hcov _ (hΦ f hf)
    let r' : T := ⟨⟨r, hr⟩, f, hf, hfr⟩
    exact ⟨_, ⟨r', rfl⟩, hrefl _ _ hf r'.2.choose_spec.choose
      (hfr.trans hA' (r'.2.choose_spec.choose_spec.symm hA'))⟩

/-- If a cylinder on `A` has degenerate edges at the first and invertible edges at the last
vertices of the simplices outside `A`, small extensions at its second end give small extensions at
its first end. -/
theorem of_cylinder [Quasicategory X] (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌))
    (G : (A : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (hfirst : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) → ∃ z : X _⦋0⦌,
      homotopyTrace G ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩ = X.σ 0 z)
    (hlast : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∉ A.obj (op ⦋n + 1⦌) →
      Nonempty (Edge.mk' (homotopyTrace G
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b, hA _⟩)).InvStruct)
    (h : HasSmallExtensions.{w} A (ι₁ ≫ G)) : HasSmallExtensions.{w} A (ι₀ ≫ G) := by
  have key : ∀ f, A.ι ≫ f = ι₀ ≫ G → ∃ K : B ⊗ Δ[1] ⟶ X,
      (A.ι ▷ Δ[1]) ≫ K = G ∧ ι₀ ≫ K = f := fun f hf =>
    exists_cylinder_zero A hA G f hf.symm hfirst
  choose K hK hK₀ using key
  refine of_injective hA h (fun f hf => ι₁ ≫ K f hf)
    (fun f hf => by rw [← ι₁_comp_assoc, hK]) fun f f' hf hf' hΦ => ?_
  obtain ⟨H, H₀, H₁, HA⟩ := hΦ
  obtain ⟨L, hLA, hL₀, hL₁, -⟩ := exists_square_one A
    ((fst (A : SSet.{u}) Δ[1] ▷ Δ[1]) ≫ G) (K f hf) (K f' hf') H
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp, hK])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, hK])
    (by
      rw [HA, ← ι₁_comp_assoc, hK]
      exact ι₁_comp_assoc _ _)
    H₀ H₁ fun n b hb => (hlast n b hb).map fun I => I.ofEq
      ((congrArg (homotopyTrace · _) (hK f' hf')).symm.trans (homotopyTrace_whiskerRight _ _ _))
  refine ⟨ι₀ ≫ L, ?_, ?_, ?_⟩
  · rw [← ι₀_comp_assoc, hL₀, hK₀]
  · rw [← ι₀_comp_assoc, hL₁, hK₀]
  · rw [← ι₀_comp_assoc, hLA, ι₀_comp_assoc, hf]

end HasSmallExtensions

end InfinityCat
