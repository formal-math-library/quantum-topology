import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.SchurClasses

/-!
# Flags detect classes

Over the quotient stack of a web lies that of a web where some indices of the strands are split off.
The inverse images of classes there determine the classes.

## Main definitions

* `WebsterWilliamson.QuotientStack.TwistClasses.mul`: products of classes between the Tate twists.
* `WebsterWilliamson.Web.Splits`: webs in which some indices are split off.

## Main results

* `WebsterWilliamson.QuotientStack.ChernClasses.value_mul`: the value of a product of polynomials.
* `WebsterWilliamson.Web.exists_flags`: finitely many indices can be split off, such that classes
  are determined by their inverse images.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson

open QuotientStack Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ)

namespace QuotientStack

variable {S T : QuotientStack k} {d d' : ℕ}

/-- Classes between the Tate twists are determined by their inverse images, if all classes are. -/
theorem TwistClasses.eq_of_pull_eq {φ : Map T S} (hφ : φ.IsSmooth)
    (h : ∀ P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]),
      Function.Injective (Classes.pull @hφ P))
    {z z' : TwistClasses F ℓ S d} (hz : z.pull @hφ = z'.pull @hφ) : z = z' := by
  funext b b' hb
  rw [← Classes.product_unit z hb, ← Classes.product_unit z' hb]
  refine congrFun (congrFun (h _ ?_) b') _
  rw [Classes.pull_product, Classes.pull_product, hz]

/-- The products of classes between the Tate twists. -/
def TwistClasses.mul (z : TwistClasses F ℓ S d) (z' : TwistClasses F ℓ S d') :
    TwistClasses F ℓ S (d + d') :=
  fun b b' h ↦ (z b (b + d) rfl).comp (z' (b + d) b' (by rw [← h]; push_cast; ring)) (by ring)

variable (z : TwistClasses F ℓ S d) (z' : TwistClasses F ℓ S d')

theorem Classes.product_mul {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (x : Classes P) :
    Classes.product (z.mul z') x = Classes.product z' (Classes.product z x) := by
  refine (Classes.eq_product (fun b n hn ↦ ?_) fun b b' hb n ↦ ?_).symm
  · obtain hn' | hn' := lt_or_ge n (2 * d')
    · exact Classes.product_apply_of_lt _ hn' _
    · exact Classes.product_apply_eq_zero _ (sub_add_cancel b d') (Nat.sub_add_cancel hn')
        (Classes.product_apply_of_lt _ (by omega) _)
  · rw [Classes.product_apply z' (b := b + d) (by rw [← hb]; push_cast; ring) (n := n + 2 * d)
      (by ring), Classes.product_apply z rfl rfl]
    exact Ext.comp_assoc _ _ _ _ _ (by ring)

theorem TwistClasses.pull_mul {φ : Map T S} (hφ : φ.IsSmooth) :
    (z.mul z').pull @hφ = (z.pull @hφ).mul (z'.pull @hφ) :=
  funext fun b ↦ funext fun b' ↦ funext fun _ ↦ extMap_comp ℤ_[ℓ] (inverseImage hφ ℤ_[ℓ])
    (constantIso F hφ ℓ (b + d)) (constantIso F hφ ℓ b') (z b (b + d) rfl) (z' (b + d) b' _) _

theorem Classes.injective_pull_comp {U : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {θ : Map T U} (hθ : θ.IsSmooth) {ψ : Map S U} (hψ : ψ.IsSmooth) (h : θ.comp φ = ψ)
    {P : Sheaf (etaleTopology U F) (ModuleCat.{0} ℤ_[ℓ])}
    (h₁ : Function.Injective (Classes.pull @hφ ((inverseImage hθ ℤ_[ℓ]).obj P)))
    (h₂ : Function.Injective (Classes.pull @hθ P)) : Function.Injective (Classes.pull @hψ P) := by
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hφ @hθ @hψ h P
  refine fun u v huv ↦ h₂ (h₁ ?_)
  rw [hα, hα, huv]

/-- If the inverse image of a class is the value of a polynomial, then products with the class
become products with the polynomial. -/
theorem ChernClasses.pull_product_eq_eval [IsAlgClosed F] {ι : Type} {χ : ι → Character T}
    {f : MvPolynomial ι ℤ_[ℓ]} (hf : f.IsHomogeneous d) {φ : Map T S} (hφ : φ.IsSmooth)
    {z : TwistClasses F ℓ S d} (hz : z.pull @hφ = c.value χ d f)
    {P : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])} (x : Classes P) :
    Classes.pull @hφ P (Classes.product z x) = c.eval χ f (Classes.pull @hφ P x) := by
  rw [Classes.pull_product, hz, ← c.eval_eq_product _ hf]

theorem ChernClasses.value_mul [IsAlgClosed F] {ι : Type} (χ : ι → Character S)
    {f f' : MvPolynomial ι ℤ_[ℓ]} (hf : f.IsHomogeneous d) (hf' : f'.IsHomogeneous d') :
    c.value χ (d + d') (f * f') = (c.value χ d f).mul (c.value χ d' f') := by
  funext b b' h
  have key : c.eval χ (f * f') (Classes.unit F ℓ S b) =
      Classes.product ((c.value χ d f).mul (c.value χ d' f')) (Classes.unit F ℓ S b) := by
    rw [mul_comm, map_mul, Module.End.mul_apply, c.eval_eq_product _ hf, c.eval_eq_product _ hf',
      Classes.product_mul]
  exact (congrFun (congrFun key b') _).trans (Classes.product_unit _ h)

end QuotientStack

namespace Web

variable {V W : Web N} {x : W.Edge} [IsAlgClosed F]

include c in
/-- If one index is split off, then the inverse images of classes are injective. -/
theorem Hom.IsSplit.injective_pull {f : V.Hom W} {p : Fin N} (h : f.IsSplit x p)
    (hf : (f.map k).IsSmooth) (P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Injective (Classes.pull @hf P) := by
  have h₀ : 0 < Fintype.card {q // W.edge x q = W.edge x p} := Fintype.card_pos_iff.2 ⟨⟨p, rfl⟩⟩
  let i : Fin (Fintype.card {q // W.edge x q = W.edge x p}) := ⟨0, h₀⟩
  have key (y : Classes P) : ∑ j : Fin _, (c.mul h.character ^ (j : ℕ)) (Classes.pull @hf P
      ((Pi.single i y : _ → Classes P) j)) = Classes.pull @hf P y := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, map_zero, map_zero])
      (by simp), Pi.single_eq_same]
    rfl
  exact fun y y' hy ↦ Pi.single_injective i
    ((h.bijective_sum_pow c @hf rfl P).1 ((key y).trans (hy.trans (key y').symm)))

omit [Fintype k] [IsAlgClosed F] in
theorem Hom.isSmooth_comp {V' : Web N} {g : V.Hom W} {f : V'.Hom V} (hg : (g.map k).IsSmooth)
    (hf : (f.map k).IsSmooth) : ((g.comp f).map k).IsSmooth :=
  Map.IsSmooth.comp @hg @hf

include c in
/-- The inverse images of classes stay injective, if one more index is split off. -/
theorem Hom.IsSplit.injective_pull_comp {V' : Web N} {g : V.Hom W} {f : V'.Hom V} {y : V.Edge}
    {p : Fin N} (h : f.IsSplit y p) (hg : (g.map k).IsSmooth)
    (hψ : ((g.comp f).map k).IsSmooth)
    {P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])}
    (hi : Function.Injective (Classes.pull @hg P)) : Function.Injective (Classes.pull @hψ P) :=
  have hf : (f.map k).IsSmooth := h.isSmooth
  Classes.injective_pull_comp @hf @hg @hψ (Web.Hom.map_comp ..) (h.injective_pull c @hf _) hi

section Splits

variable {α : Type}

/-- Some indices are split off from their strands. -/
def Splits (V : Web N) (y : α → V.Edge) (p : α → Fin N) : Prop :=
  ∀ a q, V.edge (y a) q = V.edge (y a) (p a) → q = p a

/-- The characters of the indices that are split off. -/
def Splits.character {y : α → V.Edge} {p : α → Fin N} (h : V.Splits y p) (k : Type) [CommRing k]
    (a : α) : Character (V.stack k) :=
  V.strandCharacter k (y a) (p a) (h a)

include c in
variable (k F ℓ) in
/-- Finitely many indices of edges can be split off, such that the inverse images of classes are
injective. -/
theorem exists_flags [Finite α] (y : α → W.Edge) (p : α → Fin N) :
    ∃ (V : Web N) (g : V.Hom W), (g.map k).IsSmooth ∧
      (∀ (hg : (g.map k).IsSmooth) (P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])),
        Function.Injective (Classes.pull @hg P)) ∧ V.Splits (g.edge ∘ y) p := by
  classical
  have := Fintype.ofFinite α
  suffices ∀ s : Finset α, ∃ (V : Web N) (g : V.Hom W), (g.map k).IsSmooth ∧
      (∀ (hg : (g.map k).IsSmooth) (P : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])),
        Function.Injective (Classes.pull @hg P)) ∧
      ∀ a ∈ s, ∀ q, V.edge (g.edge (y a)) q = V.edge (g.edge (y a)) (p a) → q = p a by
    obtain ⟨V, g, hg, hi, hs⟩ := this Finset.univ
    exact ⟨V, g, @hg, hi, fun a ↦ hs a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    let f : W.Hom W := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ _ ↦ id, fun _ _ _ ↦ id⟩
    have hf := (f.isEquivalence_map_of_bijective k Function.bijective_id Function.bijective_id
      (fun _ _ _ ↦ id) fun _ _ _ ↦ id).isAffineBundle
    exact ⟨W, f, hf.isSmooth, fun _ P ↦ (Classes.bijective_pull hf P).1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, g, hg, hi, hs⟩ := ih
    have h := V.isSplit_fromSplitOff (g.edge (y a)) (p a)
    refine ⟨_, g.comp (V.fromSplitOff (g.edge (y a)) (p a)), Hom.isSmooth_comp @hg h.isSmooth,
      fun hψ P ↦ ?_, fun b hb q hq ↦ ?_⟩
    · exact h.injective_pull_comp c @hg @hψ (hi @hg P)
    · replace hq : V.splitEdge (g.edge (y a)) (p a) (g.edge (y b)) q =
        V.splitEdge (g.edge (y a)) (p a) (g.edge (y b)) (p b) := hq
      obtain rfl | hb := Finset.mem_insert.1 hb
      · exact ((V.splitEdge_self_eq_iff _ _).1 hq).resolve_right fun h ↦ h.2.1 rfl
      · exact hs b hb q (V.edge_eq_of_splitEdge _ _ hq)

end Splits

end Web

end WebsterWilliamson
