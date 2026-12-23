import Canon.Lemmas.GeometricCanonicalBasis.LocalBasis
import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Sections of short exact sequences of sheaves of modules

An epimorphism of sheaves of modules is surjective on sections locally, and in a short exact
sequence the sections of the first sheaf are the kernel of the second map. Hence local bases of
two of the three sheaves of a short exact sequence give local bases of the third one.

## Main results

* `exists_local_lift`: sections lift locally along epimorphisms.
* `exists_app_eq_of_app_eq_zero`: exactness at the middle sheaf.
* `isLocalBasis_of_shortExact`, `exists_isLocalBasis_kernel`, `isLocalBasis_cokernel`: local bases
  and short exact sequences.
-/

universe v u w

open CategoryTheory Opposite

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {M N : SheafOfModules.{w} R}

/-- Sections of sheaves of modules lift locally along epimorphisms. -/
theorem exists_local_lift (g : M ⟶ N) [Epi g] {U : C} (s : N.val.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ t : M.val.obj (op V),
      g.val.app (op V) t = N.val.map f.op s := by
  have := epi_toSheaf_map g
  have h : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R).map g) :=
    (Sheaf.isLocallySurjective_iff_epi' _ _).2 this
  refine ⟨_, Presheaf.imageSieve_mem J ((SheafOfModules.toSheaf R).map g).hom s, fun _ _ hf ↦ ?_⟩
  exact hf

/-- Finite families of sections lift locally along epimorphisms. -/
theorem exists_local_lift_family (g : M ⟶ N) [Epi g] {I : Type*} [Fintype I] {U : C}
    (s : I → N.val.obj (op U)) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ t : I → M.val.obj (op V), ∀ i, g.val.app (op V) (t i) = N.val.restrictₛₗ f.op (s i) := by
  choose S hS h using fun i ↦ exists_local_lift g (s i)
  let T : J.Cover U := Finset.univ.inf fun i ↦ ⟨S i, hS i⟩
  exact ⟨T, T.condition, fun V f hf ↦ Classical.skolem.1 fun i ↦
    h i f ((Finset.inf_le (Finset.mem_univ i) : T ≤ ⟨S i, hS i⟩) _ hf)⟩

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A monomorphism of sheaves of modules is injective on sections. -/
theorem injective_app (f : M ⟶ N) [Mono f] (U : Cᵒᵖ) : Function.Injective (f.val.app U) :=
  (ModuleCat.mono_iff_injective _).1
    (inferInstanceAs (Mono ((SheafOfModules.evaluation R U).map f)))

/-- In an exact sequence of sheaves of modules that begins with a monomorphism, the sections of the
first sheaf are the kernel of the second map. -/
theorem exists_app_eq_of_app_eq_zero {S : ShortComplex (SheafOfModules.{w} R)} (hS : S.Exact)
    [Mono S.f] {U : Cᵒᵖ} (s : S.X₂.val.obj U) (hs : S.g.val.app U s = 0) :
    ∃ t : S.X₁.val.obj U, S.f.val.app U t = s :=
  (ShortComplex.moduleCat_exact_iff _).1
    (hS.map_of_mono_of_preservesKernel (SheafOfModules.evaluation R U) ‹_› inferInstance) s hs

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Morphisms of sheaves of modules commute with restriction. -/
theorem app_restrict (f : M ⟶ N) {U V : C} (g : V ⟶ U) (s : M.val.obj (op U)) :
    f.val.app (op V) (M.val.restrictₛₗ g.op s) = N.val.restrictₛₗ g.op (f.val.app (op U) s) :=
  PresheafOfModules.naturality_apply f.val g.op s

variable {S : ShortComplex (SheafOfModules.{w} R)} {U : C} {K Q : Type*} [Fintype K] [Fintype Q]

/-- Local bases of the ends of a short exact sequence give a local basis of the sheaf in the middle
if the second one lifts. -/
theorem isLocalBasis_of_shortExact (hS : S.ShortExact) {a : K → S.X₁.val.obj (op U)}
    (h₁ : IsLocalBasis a) {b : Q → S.X₂.val.obj (op U)}
    (h₃ : IsLocalBasis fun i ↦ S.g.val.app (op U) (b i)) :
    IsLocalBasis (Sum.elim (fun i ↦ S.f.val.app (op U) (a i)) b) := fun V g ↦ by
  have := hS.mono_f
  have h₁ := h₁ g
  have h₃ := h₃ g
  simp only [← app_restrict] at h₃
  convert bijective_linearCombination_of_exact (φ := (S.f.val.app (op V)).hom)
    (ψ := (S.g.val.app (op V)).hom) (injective_app S.f (op V)) (fun x ↦ ⟨fun hx ↦
      exists_app_eq_of_app_eq_zero hS.exact x hx, ?_⟩) h₁ h₃ using 3
  · exact funext (Sum.rec (fun i ↦ (app_restrict S.f g (a i)).symm) fun _ ↦ rfl)
  · rintro ⟨y, rfl⟩
    exact congrArg (fun f : S.X₁ ⟶ S.X₃ ↦ f.val.app (op V) y) S.zero

/-- If a part of a local basis maps to a local basis, the rest gives a local basis of the kernel. -/
theorem exists_isLocalBasis_kernel (hS : S.Exact) [Mono S.f] {s : K → S.X₂.val.obj (op U)}
    {t : Q → S.X₂.val.obj (op U)} (h₂ : IsLocalBasis (Sum.elim s t))
    (h₃ : IsLocalBasis fun k ↦ S.g.val.app (op U) (s k)) :
    ∃ a : Q → S.X₁.val.obj (op U), IsLocalBasis a := by
  let φ (V : C) : S.X₁.val.obj (op V) →ₗ[R.obj.obj (op V)] S.X₂.val.obj (op V) :=
    (S.f.val.app (op V)).hom
  let ψ (V : C) : S.X₂.val.obj (op V) →ₗ[R.obj.obj (op V)] S.X₃.val.obj (op V) :=
    (S.g.val.app (op V)).hom
  choose B hB using fun q ↦ h₃.bijective.2 (-ψ U (t q))
  choose a ha using fun q ↦ exists_app_eq_of_app_eq_zero hS
    (Fintype.linearCombination (R.obj.obj (op U)) s (B q) + t q) (by
      refine (map_add (ψ U) _ _).trans ?_
      rw [map_linearCombination]
      exact (congrArg (· + ψ U (t q)) (hB q)).trans (neg_add_cancel _))
  refine ⟨a, fun V g ↦ ?_⟩
  have h₄ := h₂ g
  have h₅ := (h₃ g).1
  simp only [← app_restrict] at h₅
  refine bijective_linearCombination_kernel (φ := φ V) (ψ := ψ V) (injective_app S.f (op V))
    (fun x ↦ congrArg (fun f : S.X₁ ⟶ S.X₃ ↦ f.val.app (op V) x) S.zero)
    (s := fun k ↦ S.X₂.val.restrictₛₗ g.op (s k)) (t := fun q ↦ S.X₂.val.restrictₛₗ g.op (t q))
    ?_ h₅ (B := fun q k ↦ R.obj.map g.op (B q k)) fun q ↦ ?_
  · convert h₄ using 3
    exact funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)
  · refine (app_restrict S.f g (a q)).trans ?_
    rw [ha, map_add, restrict_linearCombination]

/-- If a part of a local basis comes from a local basis of the kernel, the rest maps to a local
basis of the quotient. -/
theorem isLocalBasis_cokernel [J.HasSheafCompose (forget RingCat.{w})] (hS : S.ShortExact)
    {a : K → S.X₁.val.obj (op U)} (h₁ : IsLocalBasis a) {b : Q → S.X₂.val.obj (op U)}
    (h₂ : IsLocalBasis (Sum.elim (fun i ↦ S.f.val.app (op U) (a i)) b)) :
    IsLocalBasis fun i ↦ S.g.val.app (op U) (b i) := by
  have := hS.mono_f
  have := hS.epi_g
  let φ (V : C) : S.X₁.val.obj (op V) →ₗ[R.obj.obj (op V)] S.X₂.val.obj (op V) :=
    (S.f.val.app (op V)).hom
  let ψ (V : C) : S.X₂.val.obj (op V) →ₗ[R.obj.obj (op V)] S.X₃.val.obj (op V) :=
    (S.g.val.app (op V)).hom
  have h₃ {V : C} (g : V ⟶ U) : Function.Bijective (Fintype.linearCombination (R.obj.obj (op V))
      (Sum.elim (fun i ↦ φ V (S.X₁.val.restrictₛₗ g.op (a i)))
        fun i ↦ S.X₂.val.restrictₛₗ g.op (b i))) := by
    convert h₂ g using 3
    exact funext (Sum.rec (fun i ↦ app_restrict S.f g (a i)) fun _ ↦ rfl)
  have h₄ {V : C} (x : S.X₁.val.obj (op V)) : ψ V (φ V x) = 0 :=
    congrArg (fun f : S.X₁ ⟶ S.X₃ ↦ f.val.app (op V) x) S.zero
  refine isLocalBasis_of_local (fun V g ↦ ?_) fun V g s ↦ ?_
  · simp only [← app_restrict]
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨x, hx⟩ := exists_app_eq_of_app_eq_zero hS.exact
      (Fintype.linearCombination _ (fun i ↦ S.X₂.val.restrictₛₗ g.op (b i)) z)
      ((map_linearCombination (ψ V) _ z).trans hz)
    obtain ⟨w, rfl⟩ := (h₁ g).2 x
    have h₅ := (map_eq_zero_iff _ (h₃ g).1).1 ((linearCombination_sumElim _ _ (-w) z).trans (by
      rw [← map_linearCombination, map_neg, map_neg, ← hx]
      exact neg_add_cancel _))
    exact funext fun q ↦ congrFun h₅ (.inr q)
  · obtain ⟨T, hT, h⟩ := exists_local_lift S.g s
    refine ⟨T, hT, fun W f hf ↦ ?_⟩
    obtain ⟨t, ht⟩ := h f hf
    obtain ⟨c, rfl⟩ := (h₃ (f ≫ g)).2 t
    obtain ⟨⟨w, z⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow K Q _).symm.surjective c
    refine ⟨z, Eq.trans ?_ ht⟩
    simp only [← app_restrict, restrict_restrict]
    have h₅ := (congrArg (ψ W) (map_linearCombination (φ W)
      (fun i ↦ S.X₁.val.restrictₛₗ (f ≫ g).op (a i)) w).symm).trans (h₄ _)
    refine Eq.trans ?_ (congrArg (ψ W) (linearCombination_sumElim _ _ w z)).symm
    rw [map_add, h₅, zero_add]
    exact (map_linearCombination (ψ W) _ z).symm

omit [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Sections that map to a part of a local basis are linearly independent. -/
theorem injective_linearCombination_of_isLocalBasis (f : M ⟶ N) {s : K → M.val.obj (op U)}
    {t : Q → N.val.obj (op U)} (h : IsLocalBasis (Sum.elim (fun k ↦ f.val.app (op U) (s k)) t))
    {V : C} (g : V ⟶ U) : Function.Injective
      (Fintype.linearCombination (R.obj.obj (op V)) fun k ↦ M.val.restrictₛₗ g.op (s k)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h₁ : Sum.elim y (0 : Q → R.obj.obj (op V)) = 0 := (map_eq_zero_iff _ (h g).1).1 (by
    have h₂ := (map_linearCombination (f.val.app (op V)).hom _ y).symm.trans
      ((congrArg (f.val.app (op V)) hy).trans (map_zero (f.val.app (op V)).hom))
    rw [← h₂, Fintype.linearCombination_apply, Fintype.sum_sum_type]
    refine (congrArg _ (Finset.sum_eq_zero fun q _ ↦ zero_smul _ _)).trans ((add_zero _).trans ?_)
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (y k • ·) (app_restrict f g (s k)).symm)
  exact funext fun k ↦ congrFun h₁ (.inl k)

/-- Let `p` be an epimorphism from a sheaf with a local basis. Linearly independent sections of the
quotient that generate the images of the basis are a local basis. -/
theorem isLocalBasis_of_epi [J.HasSheafCompose (forget RingCat.{w})] (p : M ⟶ N) [Epi p]
    {e : Q → M.val.obj (op U)} (he : IsLocalBasis e) {s : K → N.val.obj (op U)}
    (h₁ : ∀ ⦃V : C⦄ (g : V ⟶ U), Function.Injective
      (Fintype.linearCombination (R.obj.obj (op V)) fun i ↦ N.val.restrictₛₗ g.op (s i)))
    {B : Matrix Q K (R.obj.obj (op U))}
    (hB : ∀ q, p.val.app (op U) (e q) = Fintype.linearCombination _ s (B q)) :
    IsLocalBasis s := by
  refine isLocalBasis_of_local h₁ fun V g x ↦ ?_
  obtain ⟨T, hT, h⟩ := exists_local_lift p x
  refine ⟨T, hT, fun W f hf ↦ ?_⟩
  obtain ⟨t, ht⟩ := h f hf
  obtain ⟨c, rfl⟩ := (he (f ≫ g)).2 t
  refine ⟨Matrix.vecMul c (B.map (R.obj.map (f ≫ g).op)), Eq.trans ?_ ht⟩
  refine Eq.trans ?_ (map_linearCombination (p.val.app (op W)).hom _ c).symm
  rw [linearCombination_vecMul]
  refine congrArg (fun s ↦ Fintype.linearCombination (R.obj.obj (op W)) s c) (funext fun q ↦ ?_)
  refine Eq.trans ?_ (app_restrict p (f ≫ g) (e q)).symm
  rw [hB, restrict_linearCombination]
  simp only [restrict_restrict]
  rfl

end ComparisonTheorems.GeometricCanonicalBasis
