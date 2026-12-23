import Canon.Lemmas.GradedModule.BoundedBelow
import Canon.Lemmas.GradedModule.LocalEnd
import Canon.Lemmas.KLR.IndecomposableProjective
import Canon.Lemmas.KLR.Positivity.Frame
import Canon.Lemmas.KTheory.EulerForm

/-!
# Indecomposable projective modules over a graded algebra with a positive frame

For a graded algebra with a positive frame `e`, `t`, every indecomposable finitely generated
graded projective module is a shift `A e i {a}`, and the integer `a - t i` is a gauge: there is
no non-zero map to a module of larger gauge, and between modules of the same gauge only
isomorphisms. Its endomorphisms are scalars.

* `CategoryTheory.eq_zero_or_eq_id_of_indecomposable`: split idempotents of an indecomposable
  object are trivial.
* `GradedModuleCatB.isLocalRing_end_of_indecomposable`: indecomposable modules have local
  endomorphism rings.
* `GradedModuleCatB.exists_gauge_of_hasPositiveFrame`: the gauge.
* `GradedModuleCatB.exists_smul_id_of_hasPositiveFrame`: scalar endomorphisms.
* `GradedModuleCatB.indecomposable_single`: `A e {a}` is indecomposable when the corner of `e`
  is scalar in degree `0`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits IdemModule

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- If an idempotent of an indecomposable object and its complement split, it is `0` or the
identity. -/
theorem eq_zero_or_eq_id_of_indecomposable {X N N' : C} (hX : Indecomposable X) (q : X ⟶ X)
    (i : N ⟶ X) (p : X ⟶ N) (hip : i ≫ p = 𝟙 N) (hpi : p ≫ i = q)
    (i' : N' ⟶ X) (p' : X ⟶ N') (hip' : i' ≫ p' = 𝟙 N') (hpi' : p' ≫ i' = 𝟙 X - q) :
    q = 0 ∨ q = 𝟙 X := by
  have hq : q ≫ q = q := by
    rw [← hpi, Category.assoc, reassoc_of% hip]
  have h1 : i ≫ p' = 0 := by
    have h : i ≫ p' = i ≫ (p ≫ i) ≫ (p' ≫ i') ≫ p' := by
      simp only [Category.assoc, reassoc_of% hip, hip', Category.comp_id]
    rw [h, hpi, hpi', ← Category.assoc q, Preadditive.comp_sub, Category.comp_id, hq, sub_self,
      zero_comp, comp_zero]
  have h2 : i' ≫ p = 0 := by
    have h : i' ≫ p = i' ≫ (p' ≫ i') ≫ (p ≫ i) ≫ p := by
      simp only [Category.assoc, reassoc_of% hip', hip, Category.comp_id]
    rw [h, hpi, hpi', ← Category.assoc (𝟙 X - q), Preadditive.sub_comp, Category.id_comp, hq,
      sub_self, zero_comp, comp_zero]
  have e : X ≅ N ⊞ N' :=
    { hom := biprod.lift p p'
      inv := biprod.desc i i'
      hom_inv_id := by rw [biprod.lift_desc, hpi, hpi', add_sub_cancel]
      inv_hom_id := by ext <;> simp [hip, hip', h1, h2] }
  rcases hX.2 N N' e with h | h
  · left
    rw [← hpi, h.eq_of_tgt p 0, zero_comp]
  · right
    have h0 : 𝟙 X - q = 0 := by rw [← hpi', h.eq_of_tgt p' 0, zero_comp]
    exact (sub_eq_zero.1 h0).symm

end CategoryTheory

namespace GradedModuleCatB

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Over a graded algebra with finite-dimensional pieces an indecomposable finitely generated
graded module has a local endomorphism ring. -/
theorem isLocalRing_end_of_indecomposable (hfin : ∀ n, Module.Finite k (𝒜 n))
    {M : GradedModuleCatB 𝒜} [Module.Finite A M] (hM : Indecomposable M) :
    IsLocalRing (End M) := by
  have := finite_hom hfin M M
  refine Linear.isLocalRing_end_of_forall_idempotent k M hM.1 fun q hq => ?_
  obtain ⟨N, i, p, hip, hpi⟩ := exists_split_idempotent M q hq
  obtain ⟨N', i', p', hip', hpi'⟩ := exists_split_idempotent M (𝟙 M - q) (by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
      hq]
    abel)
  exact eq_zero_or_eq_id_of_indecomposable hM q i p hip hpi i' p' hip' hpi'

end GradedModuleCatB

namespace IdemModule.Datum

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- A homogeneous matrix fixed on the right by the second idempotent matrix gives a map of the
modules that are cut out. -/
theorem exists_hom_vecMul (P : Datum 𝒜 ι) (P' : Datum 𝒜 ι') (u : Matrix ι ι' A)
    (hu : u * P'.matrix = u) (hh : IsHomog 𝒜 P.shift P'.shift u) :
    ∃ f : P.module ⟶ P'.module,
      ∀ w : carrier P.matrix, (f.1 w : carrier P'.matrix).1 = Matrix.vecMul w.1 u :=
  ⟨⟨mapOfMatrix P.matrix u hu, fun _ _ hx => mapOfMatrix_mem_piece 𝒜 P.matrix hu hh hx⟩,
    fun _ => rfl⟩

/-- The entry of a map between modules cut out by idempotents of degree zero. -/
theorem exists_entry_single (e f : A) (he : e * e = e) (hf : f * f = f) (he0 : e ∈ 𝒜 0)
    (hf0 : f ∈ 𝒜 0) (a b : ℤ)
    (g : (single e he he0 a).module ⟶ (single f hf hf0 b).module) :
    ∃ u ∈ 𝒜 (a - b), e * u * f = u ∧
      ∀ w : carrier (single e he he0 a).matrix,
        (g.1 w : carrier (single f hf hf0 b).matrix).1 () = w.1 () * u := by
  classical
  have hw : ∀ w : carrier (single e he he0 a).matrix,
      (g.1 w : carrier (single f hf hf0 b).matrix).1 () =
        w.1 () * matrixOfMap (single e he he0 a).idem (p' := (single f hf hf0 b).matrix)
          g.1 () () := by
    intro w
    refine (congrFun (vecMul_matrixOfMap (single e he he0 a).idem
      (p' := (single f hf hf0 b).matrix) g.1 w) ()).symm.trans ?_
    simp [Matrix.vecMul, dotProduct]
  refine ⟨_, matrixOfMap_isHomog 𝒜 (single e he he0 a).idem (single e he he0 a).homog
    (p' := (single f hf hf0 b).matrix) g.1 g.2 () (), ?_, hw⟩
  set u := matrixOfMap (single e he he0 a).idem (p' := (single f hf hf0 b).matrix) g.1 () ()
  have h1 : (row (single e he he0 a).idem () : carrier (single e he he0 a).matrix).1 () = e :=
    coe_row _ _ _
  have h2 : e * u = u := by
    rw [← h1]
    exact (hw _).symm
  have h3 : u * f = u := by
    have h4 := congrFun (mem_carrier.1 (g.1 (row (single e he he0 a).idem ())).2) ()
    simp [Matrix.vecMul, dotProduct, single] at h4
    exact h4
  rw [mul_assoc, h3, h2]

/-- The entry of an element of the module cut out by an idempotent of degree zero is fixed by
the idempotent. -/
theorem single_coe_mul (e : A) (he : e * e = e) (he0 : e ∈ 𝒜 0) (a : ℤ)
    (w : carrier (single e he he0 a).matrix) : w.1 () * e = w.1 () := by
  have h := congrFun (mem_carrier.1 w.2) ()
  simp [Matrix.vecMul, dotProduct, single] at h
  exact h

/-- An endomorphism of the module cut out by an idempotent with scalar corner is a scalar. -/
theorem exists_eq_smul_id_single (e : A) (he : e * e = e) (he0 : e ∈ 𝒜 0)
    (hs : ∀ x ∈ 𝒜 0, ∃ z : k, e * x * e = z • e) (a : ℤ)
    (g : (single e he he0 a).module ⟶ (single e he he0 a).module) : ∃ z : k, g = z • 𝟙 _ := by
  obtain ⟨u, hu, hu', hval⟩ := exists_entry_single e e he he he0 he0 a a g
  rw [sub_self] at hu
  obtain ⟨z, hz⟩ := hs u hu
  rw [hu'] at hz
  refine ⟨z, GradedModuleCatB.hom_ext_apply fun w => Subtype.ext (funext fun _ => ?_)⟩
  refine (hval w).trans ?_
  rw [hz, Algebra.mul_smul_comm, single_coe_mul e he he0 a w, Algebra.smul_def]
  rfl

end IdemModule.Datum

namespace GradedModuleCatB

variable {k : Type v} {A : Type u} [Field k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- If the orthogonal idempotents `e` have sum `1`, an indecomposable finitely generated graded
projective module is a shift of some `A e l`, provided these are indecomposable. -/
theorem exists_iso_single (hfin : ∀ n, Module.Finite k (𝒜 n)) {r : ℕ} {e : Fin r → A}
    (he : CompleteOrthogonalIdempotents e) (h0 : ∀ l, e l ∈ 𝒜 0)
    (hs : ∀ l, ∀ a ∈ 𝒜 0, ∃ z : k, e l * a * e l = z • e l) {X : GradedModuleCatB 𝒜}
    (hX : isFGProjective 𝒜 X) (hind : Indecomposable X) :
    ∃ (l : Fin r) (a : ℤ), e l ≠ 0 ∧
      Nonempty (X ≅ (Datum.single (e l) (he.idem l) (h0 l) a).module) := by
  classical
  obtain ⟨n, P, ⟨φ⟩⟩ := Datum.exists_iso_module ⟨X, hX⟩
  have hP : Indecomposable P.module := hind.of_iso φ
  have := P.isFGProjective_module.1
  have := isLocalRing_end_of_indecomposable hfin hP
  let S : Fin n × Fin r → Datum 𝒜 Unit := fun x =>
    Datum.single (e x.2) (he.idem x.2) (h0 x.2) (P.shift x.1)
  let col : ∀ x : Fin n × Fin r, Matrix (Fin n) Unit A := fun x =>
    Matrix.of fun i _ => P.matrix i x.1 * e x.2
  let rw' : ∀ x : Fin n × Fin r, Matrix Unit (Fin n) A := fun x =>
    Matrix.of fun _ j => e x.2 * P.matrix x.1 j
  have hout : ∀ x, ∃ f : P.module ⟶ (S x).module,
      ∀ w : IdemModule.carrier P.matrix,
        (f.1 w : IdemModule.carrier (S x).matrix).1 = Matrix.vecMul w.1 (col x) := by
    intro x
    refine P.exists_hom_vecMul (S x) (col x) ?_ fun i _ => ?_
    · ext i j
      simp [S, col, Datum.single, Matrix.mul_apply, mul_assoc, (he.idem x.2).eq]
    · have h := SetLike.mul_mem_graded (P.homog i x.1) (h0 x.2)
      rwa [add_zero] at h
  have hin : ∀ x, ∃ f : (S x).module ⟶ P.module,
      ∀ w : IdemModule.carrier (S x).matrix,
        (f.1 w : IdemModule.carrier P.matrix).1 = Matrix.vecMul w.1 (rw' x) := by
    intro x
    refine (S x).exists_hom_vecMul P (rw' x) ?_ fun _ j => ?_
    · ext i j
      rw [Matrix.mul_apply]
      simp only [rw', Matrix.of_apply, mul_assoc]
      rw [← Finset.mul_sum, ← Matrix.mul_apply, P.idem]
    · have h := SetLike.mul_mem_graded (h0 x.2) (P.homog x.1 j)
      rwa [zero_add] at h
  choose f hf using hout
  choose g hg using hin
  have hsum : (∑ x, f x ≫ g x : P.module ⟶ P.module) = 𝟙 P.module := by
    refine hom_ext_apply fun w => Subtype.ext ?_
    have hmat : ∑ x, col x * rw' x = P.matrix := by
      rw [Fintype.sum_prod_type]
      refine Eq.trans ?_ P.idem
      ext i j
      rw [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, col, rw', Matrix.of_apply, Finset.univ_unique,
        Finset.sum_singleton]
      calc ∑ l, P.matrix i m * e l * (e l * P.matrix m j)
          = P.matrix i m * ((∑ l, e l) * P.matrix m j) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun l _ => by
              rw [mul_assoc, ← mul_assoc (e l), (he.idem l).eq]
        _ = P.matrix i m * P.matrix m j := by rw [he.complete, one_mul]
    let val : (P.module ⟶ P.module) →+ (Fin n → A) :=
      AddMonoidHom.mk' (fun h => (h.1 w : IdemModule.carrier P.matrix).1) fun _ _ => rfl
    have hv : ∀ x, val (f x ≫ g x) = Matrix.vecMul w.1 (col x * rw' x) := fun x => by
      refine (hg x ((f x).1 w)).trans ?_
      exact (congrArg (fun v => Matrix.vecMul v (rw' x)) (hf x w)).trans
        (Matrix.vecMul_vecMul _ _ _)
    change val (∑ x, f x ≫ g x) = w.1
    rw [map_sum, Finset.sum_congr rfl fun x _ => hv x, ← Matrix.vecMul_sum, hmat]
    exact mem_carrier.1 w.2
  obtain ⟨x, hx⟩ : ∃ x, IsUnit (End.of (f x ≫ g x)) := by
    by_contra! h
    have h1 : End.of (𝟙 P.module) ∈ nonunits (End P.module) := by
      rw [← hsum]
      exact Finset.sum_induction (fun x => End.of (f x ≫ g x)) (fun y => y ∈ nonunits _)
        (fun a b => IsLocalRing.nonunits_add) (zero_mem_nonunits.2 zero_ne_one) fun x _ => h x
    exact h1 isUnit_one
  have : IsIso (f x ≫ g x) := (isUnit_iff_isIso _).1 hx
  let g' : (S x).module ⟶ P.module := g x ≫ inv (f x ≫ g x)
  have hfg : f x ≫ g' = 𝟙 P.module := by
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hid : 𝟙 (S x).module ≠ 0 := fun h0' => hP.1 ((IsZero.iff_id_eq_zero _).2 (by
    rw [← hfg, ← Category.comp_id (f x), h0', comp_zero, zero_comp]))
  have hne : e x.2 ≠ 0 := fun hz => hid (hom_ext_apply fun w => Subtype.ext (funext fun _ => by
    refine (Datum.single_coe_mul (e x.2) (he.idem x.2) (h0 x.2) (P.shift x.1) w).symm.trans ?_
    exact (congrArg (w.1 () * ·) hz).trans (mul_zero _)))
  refine ⟨x.2, P.shift x.1, hne, ?_⟩
  have hgf : g' ≫ f x = 𝟙 _ := by
    obtain ⟨z, hz⟩ := Datum.exists_eq_smul_id_single (e x.2) (he.idem x.2) (h0 x.2) (hs x.2)
      (P.shift x.1) (g' ≫ f x)
    have hzz : (z * z - z) • 𝟙 (S x).module = 0 := by
      have h1 : (g' ≫ f x) ≫ (g' ≫ f x) = g' ≫ f x := by
        rw [Category.assoc, reassoc_of% hfg]
      rw [hz, Linear.smul_comp, Category.id_comp, smul_smul] at h1
      rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.1 hzz with h | h
    · rcases mul_eq_zero.1 (show z * (z - 1) = 0 by rw [mul_sub, mul_one, h]) with h | h
      · exfalso
        rw [h, zero_smul] at hz
        refine hP.1 ((IsZero.iff_id_eq_zero _).2 ?_)
        have h6 : 𝟙 P.module = f x ≫ (g' ≫ f x) ≫ g' := by
          rw [Category.assoc, hfg, Category.comp_id, hfg]
        rw [h6, hz, zero_comp, comp_zero]
      · rw [hz, sub_eq_zero.1 h, one_smul]
    · exact absurd h hid
  exact ⟨φ ≪≫ ⟨f x, g', hfg, hgf⟩⟩

/-- A shift of `A e {a}` is `A e {a + s}`. -/
theorem nonempty_single_shift_iso (e : A) (he : e * e = e) (h0 : e ∈ 𝒜 0) (a s : ℤ) :
    Nonempty ((Datum.single e he h0 a).module.shift s ≅ (Datum.single e he h0 (a + s)).module) :=
  ⟨isoOfLinearEquiv (M := (Datum.single e he h0 a).module.shift s)
    (N := (Datum.single e he h0 (a + s)).module) (LinearEquiv.refl A _) fun n w => by
      refine forall_congr' fun _ => ?_
      change _ ∈ 𝒜 (n - s - a) ↔ _ ∈ 𝒜 (n - (a + s))
      rw [sub_sub, add_comm s a]
      exact Iff.rfl⟩

/-- **Positive frames give gauges.** For a graded algebra with a positive frame there is an
integer `τ` of indecomposable finitely generated projective modules, additive for shifts, such
that a non-zero map goes to a module of gauge at most that of its source, and is an isomorphism
in case of equality. -/
theorem exists_gauge_of_hasPositiveFrame (hfin : ∀ n, Module.Finite k (𝒜 n))
    (h : Submodule.HasPositiveFrame 𝒜) :
    ∃ τ : GradedModuleCatB 𝒜 → ℤ,
      (∀ X, isFGProjective 𝒜 X → Indecomposable X → ∀ Y, isFGProjective 𝒜 Y → Indecomposable Y →
        ∀ f : X ⟶ Y, f ≠ 0 → τ Y ≤ τ X ∧ (τ X = τ Y → IsIso f)) ∧
      ∀ X, isFGProjective 𝒜 X → Indecomposable X → ∀ s : ℤ, τ (X.shift s) = τ X + s := by
  classical
  obtain ⟨r, e, t, he, h0, hs, hp⟩ := h
  let R : GradedModuleCatB 𝒜 → Fin r × ℤ → Prop := fun X x =>
    Nonempty (X ≅ (Datum.single (e x.1) (he.idem x.1) (h0 x.1) x.2).module)
  have hcmp : ∀ (X Y : GradedModuleCatB 𝒜) (x y : Fin r × ℤ), R X x → R Y y →
      ∀ f : X ⟶ Y, f ≠ 0 → y.2 - t y.1 ≤ x.2 - t x.1 ∧
        (x.2 - t x.1 = y.2 - t y.1 → IsIso f) := by
    rintro X Y ⟨i, a⟩ ⟨j, b⟩ ⟨φ⟩ ⟨χ⟩ f hf
    obtain ⟨u, hu, hu', hval⟩ := Datum.exists_entry_single (e i) (e j) (he.idem i) (he.idem j)
      (h0 i) (h0 j) a b (φ.inv ≫ f ≫ χ.hom)
    have hne : e i * u * e j ≠ 0 := fun hz => hf (by
      have h' : φ.inv ≫ f ≫ χ.hom = 0 := by
        refine hom_ext_apply fun w => Subtype.ext (funext fun _ => ?_)
        refine (hval w).trans ?_
        rw [← hu', hz, mul_zero]
        rfl
      rw [show f = φ.hom ≫ (φ.inv ≫ f ≫ χ.hom) ≫ χ.inv by simp, h', zero_comp, comp_zero])
    obtain ⟨h1, h2⟩ := hp i j (a - b) u hu hne
    refine ⟨show b - t j ≤ a - t i by omega, fun heq => ?_⟩
    change a - t i = b - t j at heq
    obtain ⟨v, hv, h3, h4⟩ := h2 (by omega)
    obtain ⟨g, hg⟩ := (Datum.single (e j) (he.idem j) (h0 j) b).exists_hom_vecMul
      (Datum.single (e i) (he.idem i) (h0 i) a) (Matrix.of fun _ _ => e j * v * e i)
      (by ext p q; simp [Datum.single, Matrix.mul_apply, mul_assoc, (he.idem i).eq])
      (fun _ _ => by
        have h5 := SetLike.mul_mem_graded (SetLike.mul_mem_graded (h0 j) hv) (h0 i)
        simp only [zero_add, add_zero, neg_sub] at h5
        exact h5)
    have hg' : ∀ w : IdemModule.carrier (Datum.single (e j) (he.idem j) (h0 j) b).matrix,
        (g.1 w : IdemModule.carrier (Datum.single (e i) (he.idem i) (h0 i) a).matrix).1 () =
          w.1 () * (e j * v * e i) := fun w => by
      rw [hg]
      simp [Matrix.vecMul, dotProduct]
    rw [hu'] at h3 h4
    have hiso : IsIso (φ.inv ≫ f ≫ χ.hom) := by
      refine ⟨g, hom_ext_apply fun w => Subtype.ext (funext fun _ => ?_),
        hom_ext_apply fun w => Subtype.ext (funext fun _ => ?_)⟩
      · refine (hg' _).trans ((congrArg (· * (e j * v * e i)) (hval w)).trans ?_)
        rw [mul_assoc, h3]
        exact Datum.single_coe_mul (e i) (he.idem i) (h0 i) a w
      · refine (hval _).trans ((congrArg (· * u) (hg' w)).trans ?_)
        rw [mul_assoc, h4]
        exact Datum.single_coe_mul (e j) (he.idem j) (h0 j) b w
    rw [show f = φ.hom ≫ (φ.inv ≫ f ≫ χ.hom) ≫ χ.inv by simp]
    infer_instance
  have heq : ∀ (X : GradedModuleCatB 𝒜) (x y : Fin r × ℤ), ¬ IsZero X → R X x → R X y →
      x.2 - t x.1 = y.2 - t y.1 := fun X x y hz hx hy =>
    have h1 : 𝟙 X ≠ 0 := fun h => hz ((IsZero.iff_id_eq_zero _).2 h)
    le_antisymm (hcmp X X y x hy hx (𝟙 X) h1).1 (hcmp X X x y hx hy (𝟙 X) h1).1
  let τ : GradedModuleCatB 𝒜 → ℤ := fun X =>
    if hX : ∃ x, R X x then hX.choose.2 - t hX.choose.1 else 0
  have hτ : ∀ X x, ¬ IsZero X → R X x → τ X = x.2 - t x.1 := fun X x hz hx => by
    simp only [τ, dif_pos (⟨x, hx⟩ : ∃ x, R X x)]
    exact heq X _ x hz (⟨x, hx⟩ : ∃ x, R X x).choose_spec hx
  have hR : ∀ X, isFGProjective 𝒜 X → Indecomposable X → ∃ x, R X x := fun X hX hind => by
    obtain ⟨l, a, -, hla⟩ := exists_iso_single hfin he h0 hs hX hind
    exact ⟨(l, a), hla⟩
  refine ⟨τ, fun X hX hXi Y hY hYi f hf => ?_, fun X hX hXi s => ?_⟩
  · obtain ⟨x, hx⟩ := hR X hX hXi
    obtain ⟨y, hy⟩ := hR Y hY hYi
    rw [hτ X x hXi.1 hx, hτ Y y hYi.1 hy]
    exact hcmp X Y x y hx hy f hf
  · obtain ⟨x, ⟨φ⟩⟩ := hR X hX hXi
    obtain ⟨χ⟩ := nonempty_single_shift_iso (e x.1) (he.idem x.1) (h0 x.1) x.2 s
    have hz : ¬ IsZero (X.shift s) := fun hz =>
      hXi.1 ((isZero_iff_forall_eq_zero X).2 ((isZero_iff_forall_eq_zero (X.shift s)).1 hz))
    rw [hτ X x hXi.1 ⟨φ⟩, hτ (X.shift s) (x.1, x.2 + s) hz
      ⟨(shiftFunctor 𝒜 s).mapIso φ ≪≫ χ⟩]
    ring

/-- Over a graded algebra with a positive frame the endomorphisms of an indecomposable finitely
generated graded projective module are scalars. -/
theorem exists_smul_id_of_hasPositiveFrame (hfin : ∀ n, Module.Finite k (𝒜 n))
    (h : Submodule.HasPositiveFrame 𝒜) {X : GradedModuleCatB 𝒜} (hX : isFGProjective 𝒜 X)
    (hind : Indecomposable X) (f : X ⟶ X) : ∃ z : k, f = z • 𝟙 X := by
  obtain ⟨r, e, t, he, h0, hs, -⟩ := h
  obtain ⟨i, a, -, ⟨φ⟩⟩ := exists_iso_single hfin he h0 hs hX hind
  obtain ⟨z, hz⟩ := Datum.exists_eq_smul_id_single (e i) (he.idem i) (h0 i) (hs i) a
    (φ.inv ≫ f ≫ φ.hom)
  refine ⟨z, ?_⟩
  rw [show f = φ.hom ≫ (φ.inv ≫ f ≫ φ.hom) ≫ φ.inv by simp, hz, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, φ.hom_inv_id]

/-- If the corner of a non-zero idempotent `e` is scalar in degree `0`, the module `A e {a}` is
indecomposable. -/
theorem indecomposable_single {e : A} (he : e * e = e) (he0 : e ∈ 𝒜 0) (hne : e ≠ 0)
    (hs : ∀ x ∈ 𝒜 0, ∃ z : k, e * x * e = z • e) (a : ℤ) :
    Indecomposable (Datum.single e he he0 a).module := by
  have hid : 𝟙 (Datum.single e he he0 a).module ≠ 0 := fun h => hne (by
    have h1 := congrArg (fun g : (Datum.single e he he0 a).module ⟶ _ =>
      (g.1 (row (Datum.single e he he0 a).idem ()) :
        IdemModule.carrier (Datum.single e he he0 a).matrix).1 ()) h
    exact (coe_row (Datum.single e he he0 a).idem () ()).symm.trans h1)
  refine indecomposable_of_idem (fun hz => hid ((IsZero.iff_id_eq_zero _).1 hz)) fun p hp => ?_
  obtain ⟨z, rfl⟩ := Datum.exists_eq_smul_id_single e he he0 hs a p
  rw [Linear.smul_comp, Category.id_comp, smul_smul] at hp
  have h : (z * z - z) • 𝟙 (Datum.single e he he0 a).module = 0 := by rw [sub_smul, hp, sub_self]
  rcases mul_eq_zero.1 (show z * (z - 1) = 0 by
    rw [mul_sub, mul_one, (smul_eq_zero.1 h).resolve_right hid]) with h0 | h0
  · exact Or.inl (by rw [h0, zero_smul])
  · exact Or.inr (by rw [sub_eq_zero.1 h0, one_smul])

end GradedModuleCatB
