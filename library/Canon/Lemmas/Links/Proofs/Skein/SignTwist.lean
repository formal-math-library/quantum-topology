import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Manifold.CircleClassRealisation
import Canon.Lemmas.Skein.SqrtSignTwist
import Canon.Lemmas.Surface.SimpleLoopTwoPoints
import Canon.Published.Skein.SignTwist

/-!
# The sign twist of a skein algebra by a function without zeros

A complex function `u` without zeros on a manifold has a class modulo two, the character of the
fundamental group that gives `(-1) ^ n` to a loop on which `u` winds `n` times around the origin.
The sign twist `Skein.SkeinModule.sqrtSignTwist` of the skein module by `u` multiplies a framed link
by `-1` for every component on which this class is not trivial. On a thickened connected surface it
is therefore the official sign twist `Published.Skein.signTwist` by the class of `u`.

The official form takes any class modulo two of the surface. The classes of functions are the
reductions of integral classes, and on a compact surface each of these occurs.
-/

open Set Skein SqrtSection FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.SignTwist

section Character

variable {X : Type*} [TopologicalSpace X] (u : C(X, ℂ)) (hu : ∀ x, u x ≠ 0)

/-- The class modulo two of a function without zeros, as a character of the fundamental group: a
loop on which the function winds `n` times around the origin has the value `(-1) ^ n`. -/
def windingSign (x : X) : FundamentalGroup X x →* ℤˣ :=
  (zpowersHom ℤˣ (-1)).comp (Surface.SimpleLoop.windingHom u 0 hu x)

/-- The value on an element that represents a closed curve. -/
theorem windingSign_of_representsLoop {x : X} {g : FundamentalGroup X x} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) :
    windingSign u hu x g = (-1) ^ Circle.degree ((Surface.Disc.directionFrom 0 u hu).comp γ) := by
  rw [windingSign, MonoidHom.comp_apply,
    Surface.SimpleLoop.windingHom_eq_of_representsLoop u 0 hu h, zpowersHom_apply]
  rfl

/-- A function without zeros has a square root where its direction has one. -/
theorem hasSqrtOn_direction_iff (Y : Set X) :
    HasSqrtOn (fun x => (Surface.Disc.directionFrom 0 u hu x : ℂ)) Y ↔ HasSqrtOn u Y := by
  let r : X → ℂ := fun x => (√‖u x‖ : ℝ)
  have hr : Continuous r := by fun_prop
  have hr0 (x : X) : r x ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (norm_pos_iff.2 (hu x)))
  have hr2 (x : X) : u x = Surface.Disc.directionFrom 0 u hu x * r x ^ 2 := by
    rw [Surface.Disc.coe_directionFrom, sub_zero, ← Complex.ofReal_pow,
      Real.sq_sqrt (norm_nonneg _),
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hu x)))]
  constructor
  · rintro ⟨σ, hσ, h⟩
    exact ⟨fun x => σ x * r x, hσ.mul hr.continuousOn, fun x hx => by rw [mul_pow, h x hx, hr2 x]⟩
  · rintro ⟨σ, hσ, h⟩
    refine ⟨fun x => σ x / r x, hσ.div hr.continuousOn fun x _ => hr0 x, fun x hx => ?_⟩
    rw [div_pow, h x hx, hr2 x, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hr0 x))]

/-- The sign of an injective closed curve for a function without zeros. -/
theorem pieceSign_range {H : Type*} [TopologicalSpace H] [ChartedSpace H X] [T2Space X]
    (γ : C(Circle, X)) (hγ : Function.Injective γ) :
    pieceSign u (range γ) =
      (((-1) ^ Circle.degree ((Surface.Disc.directionFrom 0 u hu).comp γ) : ℤˣ) : ℤ) := by
  have h := (hasSqrtOn_direction_iff u hu (range γ)).symm.trans
    (hasSqrtOn_range_iff_even_degree (Surface.Disc.directionFrom 0 u hu) γ hγ)
  by_cases he : Even (Circle.degree ((Surface.Disc.directionFrom 0 u hu).comp γ))
  · rw [pieceSign_of_hasSqrtOn (h.2 he), he.neg_one_zpow, Units.val_one]
  · rw [pieceSign_of_not_hasSqrtOn (fun hs => he (h.1 hs)),
      (Int.not_even_iff_odd.1 he).neg_one_zpow, Units.val_neg, Units.val_one]

end Character

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  (u : C(M, ℂ)) (hu : ∀ x, u x ≠ 0)

include hu in
/-- A function without zeros has a square root on a band when it has one on the core. -/
theorem hasSqrtOn_band_iff {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n) :
    HasSqrtOn u (band b i) ↔ HasSqrtOn u (range (hb.coreLoop i)) := by
  refine ⟨fun h => h.mono (hb.range_coreLoop_subset i), ?_⟩
  rintro ⟨σ, hσ, h⟩
  have hm (s : ℝ) : b i (s, 0) ∈ range (hb.coreLoop i) := ⟨_, hb.coreLoop_exp i s⟩
  obtain ⟨S, hS⟩ := exists_continuousMap_sq_eq ((u.comp ⟨b i, hb.continuous i⟩)) fun p => hu _
  rw [hb.hasSqrtOn_band_iff hu i S.continuous hS]
  have hc : Continuous fun s : ℝ => b i (s, 0) := (hb.continuous i).comp (by fun_prop)
  have h1 : IsSqrtOn (fun s : ℝ => u (b i (s, 0))) (fun s => σ (b i (s, 0))) univ :=
    ⟨hσ.comp hc.continuousOn fun s _ => hm s, fun s _ => h _ (hm s)⟩
  have h2 : IsSqrtOn (fun s : ℝ => u (b i (s, 0))) (fun s => S (s, 0)) univ :=
    ⟨(S.continuous.comp (by fun_prop)).continuousOn, fun s _ => hS (s, 0)⟩
  obtain ⟨κ, hκ, he⟩ := h1.exists_sign h2 isPreconnected_univ fun s _ => hu _
  have e0 : σ (b i (0, 0)) = κ * S (0, 0) := he (mem_univ 0)
  have e1 : σ (b i (1, 0)) = κ * S (1, 0) := he (mem_univ 1)
  have hp : b i (1, 0) = b i (0, 0) := by simpa using hb.2.1 i 0 0
  rw [hp, e0] at e1
  exact (mul_left_cancel₀ (by rcases hκ with rfl | rfl <;> norm_num) e1).symm

/-- The sign of a framed link for a function without zeros is the value on the link of the class of
the function modulo two. -/
theorem characterValue_windingSign [IsManifold I ∞ M] [ConnectedSpace M] (x : M)
    (L : FramedLink I M) :
    ((L.characterValue x (windingSign u hu x) : ℤˣ) : ℤ) = L.sqrtSign u := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨n, b, hb, hL⟩ := L.exists_bands
  choose g hg using fun i => exists_representsLoop x (hb.coreLoop i)
  rw [(FramedLink.hasCores_coreLoop hb hL).characterValue_eq hg, L.sqrtSign_eq_prod_band hb hL,
    Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [windingSign_of_representsLoop u hu (hg i),
    ← pieceSign_range (H := H) u hu _ (hb.coreLoop_injective i)]
  exact (pieceSign_congr (hasSqrtOn_band_iff u hu hb i)).symm

/-- On any connected manifold the sign twist multiplies a framed link by the value of the class of
the function modulo two. -/
theorem sqrtSignTwist_mk_eq [IsManifold I ∞ M] [ConnectedSpace M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) (x : M) (L : FramedLink I M) :
    SkeinModule.sqrtSignTwist o R A u u.continuous hu (SkeinModule.mk o R A L) =
      L.characterValue x (windingSign u hu x) • SkeinModule.mk o R A L := by
  rw [SkeinModule.sqrtSignTwist_mk, ← characterValue_windingSign u hu x L, Int.cast_smul_eq_zsmul,
    Units.smul_def]

end Link

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [T2Space F]
  [ConnectedSpace F] [IsManifold I ∞ F] (u : C(F × ℝ, ℂ)) (hu : ∀ p, u p ≠ 0) (x : F)

/-- The class modulo two of a function `u` on the thickened surface, as a class of the surface. -/
def surfaceClass : FundamentalGroup F x →* ℤˣ :=
  windingSign (u.comp ⟨fun y => (y, 0), by fun_prop⟩) (fun y => hu (y, 0)) x

/-- The two signs of a framed link of the thickened surface agree. -/
theorem linkSign_surfaceClass (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) :
    ((Skein.linkSign x (surfaceClass u hu x) L : ℤˣ) : ℤ) = L.sqrtSign u := by
  have : PathConnectedSpace (F × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)
  obtain ⟨n, c, hc⟩ := L.exists_hasCores
  choose g hg using fun i => exists_representsLoop (x, (0 : ℝ)) (c i)
  rw [← characterValue_windingSign u hu (x, 0) L, Skein.linkSign, hc.characterValue_eq hg,
    hc.characterValue_eq hg]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
  refine (windingSign_of_representsLoop (u.comp ⟨fun y => (y, 0), by fun_prop⟩) (fun y => hu (y, 0))
    ((hg i).map ContinuousMap.fst)).trans ?_
  rw [windingSign_of_representsLoop u hu (hg i)]
  refine congrArg _ (Circle.degree_eq_of_homotopic ⟨?_⟩)
  exact
    { toFun := fun p => Surface.Disc.directionFrom 0 u hu ((c i p.2).1, (p.1 : ℝ) * (c i p.2).2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by
        refine Circle.ext ?_
        simp [Surface.Disc.coe_directionFrom]
      map_one_left := fun z => by simp }

variable [FiniteDimensional ℝ E] (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)

/-- On the skein module of a thickened connected surface `F × ℝ`, the sign twist
`Skein.SkeinModule.sqrtSignTwist` by a continuous function `u` without zeros is the sign twist
`Published.Skein.signTwist` of the skein algebra of `F` by the class of `u` modulo two. -/
theorem sqrtSignTwist_eq :
    SkeinModule.sqrtSignTwist (thickenedOrientation o) R A u u.continuous hu =
      (Skein.signTwist x (surfaceClass u hu x) o R A).toLinearMap := by
  refine SkeinModule.hom_ext _ R A fun L => ?_
  rw [SkeinModule.sqrtSignTwist_mk, ← linkSign_surfaceClass u hu x L]
  refine Eq.trans ?_ (Skein.signTwistLinear_mk x (surfaceClass u hu x) o R A L).symm
  rw [Int.cast_smul_eq_zsmul, Units.smul_def]

/-- The sign twist `Skein.SkeinAlgebra.sqrtSignTwist` of the skein algebra by a function without
zeros on the surface is the sign twist `Published.Skein.signTwist` by its class modulo two. -/
theorem algebra_sqrtSignTwist_eq (v : C(F, ℂ)) (hv : ∀ y, v y ≠ 0) :
    SkeinAlgebra.sqrtSignTwist o R A v v.continuous hv =
      (Skein.signTwist x (windingSign v hv x) o R A).toAlgHom :=
  AlgHom.toLinearMap_injective
    (sqrtSignTwist_eq (v.comp ContinuousMap.fst) (fun p => hv p.1) x o R A)

include I in
/-- On a compact surface the classes modulo two of the functions without zeros are the reductions of
the integral classes. -/
theorem exists_surfaceClass_eq_iff [CompactSpace F] (ε : FundamentalGroup F x →* ℤˣ) :
    (∃ (u : C(F × ℝ, ℂ)) (hu : ∀ p, u p ≠ 0), surfaceClass u hu x = ε) ↔
      ∃ φ : FundamentalGroup F x →* Multiplicative ℤ, (zpowersHom ℤˣ (-1)).comp φ = ε := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨φ, rfl⟩
    have : PathConnectedSpace F := ChartedSpace.pathConnectedSpace_of_modelWithCorners I F
    have : LocallyPathConnectedSpace F :=
      ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I F
    obtain ⟨f, -, hf⟩ := Manifold.exists_contMDiff_circle_fundamentalGroupEquiv_eq (I := I)
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners I F) φ
    refine ⟨⟨fun p => f p.1, by fun_prop⟩, fun p => (f p.1).coe_ne_zero, ?_⟩
    have h : Surface.Disc.directionFrom 0 ⟨fun y => (f y : ℂ), by fun_prop⟩
        (fun y => (f y).coe_ne_zero) = f :=
      ContinuousMap.ext fun y => Circle.ext (by
        rw [Surface.Disc.coe_directionFrom, sub_zero, ContinuousMap.coe_mk, Circle.norm_coe,
          Complex.ofReal_one, div_one])
    refine congrArg _ (MonoidHom.ext fun g => Eq.trans ?_ (hf g))
    exact congrArg (fun d : C(F, Circle) =>
      Circle.fundamentalGroupEquiv (d x) (FundamentalGroup.map d x g)) h

end Surface

end Published.Links.SignTwist
