import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.TwoCover
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Cech.Resolution
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.PullbackSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Natural
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Invertible

/-!
# Values of sections of `D(E)` at resolutions on two charts

Let two affine opens cover the curve, let `V` be an affine open of the base and let `E ≅ E'` be
modules on the product, quasi-coherent with projective sections over the overlap. A section of
`D(E)` has values at resolutions of the complex of the two opens of `E'`: they form an element
of the determinant line of this complex. The values are linear, those of global sections span over
an affine base, and they commute with base change.

## Main definitions

* `AlgebraicGeometry.DetCohomology.chartValue`: the element of the determinant line.

## Main results

* `AlgebraicGeometry.DetCohomology.span_range_chartValue`
* `AlgebraicGeometry.DetCohomology.chartValue_mapAlong`
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite TopologicalSpace Matrix

namespace DetCohomology

variable {R : Type u} [CommRing R] {M₀ M₁ N₀ N₁ : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {χ : Square d d'}

/-- Every resolution of the target differs from the push of one of the source by determinant
one. -/
theorem exists_push_transition_eq_one (hχ : χ.IsQuis) (r : Res d') :
    ∃ p : Res d, transition (p.push hχ) r = 1 := by
  obtain ⟨a, f, h, hl, hdet⟩ := exists_push_eq hχ r
  exact ⟨a, (det_eq_transition (a := a.push hχ) (b := r) hl).symm.trans hdet⟩

/-- A map bijective on cohomology gives a bijection of determinant lines. -/
theorem bijective_detLineMap (hχ : χ.IsQuis) : Function.Bijective (detLineMap χ hχ) := by
  rcases isEmpty_or_nonempty (Res d) with h | ⟨⟨a⟩⟩
  · have : IsEmpty (Res d') :=
      ⟨fun r => h.false (exists_push_transition_eq_one hχ r).choose⟩
    exact ⟨fun x y _ => Subtype.ext (funext fun r => isEmptyElim r),
      fun y => ⟨0, Subtype.ext (funext fun r => isEmptyElim r)⟩⟩
  · exact detLineMap_bijective χ hχ a

end DetCohomology

namespace AlgebraicGeometry.DetCohomology

open _root_.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {E E' : (Total f S).Modules}

/-- An isomorphism of modules as a map of the complexes of two opens. -/
def pairSquare (e : E ≅ E') (V : S.left.Opens) (U₀ U₁ : X.Opens) :
    Square (pairDiff E V U₀ U₁) (pairDiff E' V U₀ U₁) where
  φ₀ :=
    { toFun := fun m => (e.hom.app (box f S U₀ V) m.1, e.hom.app (box f S U₁ V) m.2)
      map_add' := fun m m' => Prod.ext (map_add _ m.1 m'.1) (map_add _ m.2 m'.2)
      map_smul' := fun r m => Prod.ext (app_act e.hom r m.1) (app_act e.hom r m.2) }
  φ₁ :=
    { toFun := fun m => e.hom.app (box f S (U₀ ⊓ U₁) V) m
      map_add' := fun m m' => map_add _ m m'
      map_smul' := fun r m => app_act e.hom r m }
  comm m := by
    refine Eq.trans ?_ (map_sub _ _ _).symm
    exact congrArg₂ (· - ·) (app_resSec e.hom _ m.2).symm (app_resSec e.hom _ m.1).symm

/-- An isomorphism is bijective on cohomology. -/
theorem isQuis_pairSquare (e : E ≅ E') (V : S.left.Opens) (U₀ U₁ : X.Opens) :
    (pairSquare e V U₀ U₁).IsQuis := by
  have hb : ∀ A : (Total f S).Opens, Function.Bijective (e.hom.app A) := fun A =>
    ConcreteCategory.bijective_of_isIso _
  have hcomm : ∀ m : Γ(E, box f S U₀ V) × Γ(E, box f S U₁ V),
      pairDiff E' V U₀ U₁ (e.hom.app _ m.1, e.hom.app _ m.2) =
        e.hom.app _ (pairDiff E V U₀ U₁ m) :=
    (pairSquare e V U₀ U₁).comm
  refine ⟨fun m _ h => Prod.ext ((hb _).1 ((congrArg Prod.fst h).trans (map_zero _).symm))
      ((hb _).1 ((congrArg Prod.snd h).trans (map_zero _).symm)), fun n hn => ?_,
    fun y n h => ?_, fun n => ?_⟩
  · obtain ⟨m₀, hm₀⟩ := (hb (box f S U₀ V)).2 n.1
    obtain ⟨m₁, hm₁⟩ := (hb (box f S U₁ V)).2 n.2
    refine ⟨(m₀, m₁), (hb _).1 (((hcomm (m₀, m₁)).symm.trans ?_).trans (map_zero _).symm),
      Prod.ext hm₀ hm₁⟩
    rw [hm₀, hm₁]
    exact hn
  · obtain ⟨m₀, hm₀⟩ := (hb (box f S U₀ V)).2 n.1
    obtain ⟨m₁, hm₁⟩ := (hb (box f S U₁ V)).2 n.2
    refine ⟨(m₀, m₁), (hb _).1 ((hcomm (m₀, m₁)).symm.trans ?_)⟩
    rw [hm₀, hm₁]
    exact h.symm
  · obtain ⟨y, hy⟩ := (hb (box f S (U₀ ⊓ U₁) V)).2 n
    exact ⟨y, 0, by rw [map_zero, add_zero]; exact hy.symm⟩

/-- Mapping a frame by an isomorphism and back changes nothing. -/
theorem Frame.map_hom_inv (e : E ≅ E') {V : S.left.Opens} (a : Frame E V) :
    (a.map e.hom).map e.inv = a :=
  Frame.ext rfl rfl HEq.rfl (heq_of_eq (funext fun i => mapCochain₀_hom_inv e.symm (a.gen₀ i)))
    (heq_of_eq (funext fun j => mapCochain₁_hom_inv e.symm (a.gen₁ j)))

variable [IsSeparated f] [E.IsQuasicoherent] {U₀ U₁ : X.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)

/-- The Čech complex mapped to the complex of two opens of an isomorphic module. -/
abbrev chartPairSquare (e : E ≅ E') (V : S.left.Opens) (U₀ U₁ : X.affineOpens) :
    Square (cechDiff E V) (pairDiff E' V U₀.1 U₁.1) :=
  (toPair E V U₀ U₁).comp (pairSquare e V U₀.1 U₁.1)

include hcov in
/-- It is bijective on cohomology. -/
theorem isQuis_chartPairSquare (e : E ≅ E') {V : S.left.Opens} (hV : IsAffineOpen V) :
    (chartPairSquare e V U₀ U₁).IsQuis :=
  (isQuis_toPair hV U₀ U₁ hcov).comp (isQuis_pairSquare e V U₀.1 U₁.1)

variable {W : S.left.affineOpens}
  [Module.Projective Γ(S.left, W.1) Γ(E, box f S (U₀.1 ⊓ U₁.1) W.1)]

/-- A resolution of the Čech complex over an affine open as a resolution of `Rp_*E`. -/
abbrev resolutionOfRes (p : Res (cechDiff E W.1)) : Resolution E W :=
  ⟨ofApprox p.1, fun W' h => (isQuasiIso_ofApprox p.2).restrict hcov W.2 W'.2 h⟩

/-- Its resolution of the Čech complex is the one given. -/
theorem res_resolutionOfRes (p : Res (cechDiff E W.1)) : (resolutionOfRes hcov p).res = p := by
  obtain ⟨⟨cx, ψ₀, ψ₁, comm⟩, hp⟩ := p
  refine Subtype.ext ?_
  show Approx.mk cx (ofColumns fun i => ψ₀ (Pi.single i 1))
    (ofColumns fun j => (⟨(ψ₁ (Pi.single j 1) : Cochain₁ E W.1), _⟩ : cocycles E W.1)) _ = _
  congr 1 <;> exact ext_single fun i => by rw [ofColumns_single]

/-- The values of a global section of `D(E)` at the resolutions of the Čech complex. -/
def cechValue : Γ(detCohomology f S E, ⊤) →+ detLine (cechDiff E W.1) where
  toFun ω := ⟨fun p => value ω W le_top (resolutionOfRes hcov p), fun a b g h hl => by
    dsimp only
    rw [det_eq_transition hl]
    refine (sections_apply (show sections E ⊤ from ω) le_top (resolutionOfRes hcov a)
      (resolutionOfRes hcov b)).trans ?_
    rw [res_resolutionOfRes, res_resolutionOfRes]
    rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (e : E ≅ E')

/-- The values of a global section of `D(E)` at the resolutions of the complex of two opens of an
isomorphic module. -/
def chartValue : Γ(detCohomology f S E, ⊤) →+ detLine (pairDiff E' W.1 U₀.1 U₁.1) :=
  (LinearEquiv.ofBijective _
    (bijective_detLineMap (isQuis_chartPairSquare hcov e W.2))).symm.toAddEquiv.toAddMonoidHom.comp
      (cechValue hcov)

/-- At the push of a resolution of the Čech complex the value is that of the section. -/
theorem chartValue_push (ω : Γ(detCohomology f S E, ⊤)) (p : Res (cechDiff E W.1)) :
    (chartValue (W := W) hcov e ω).1 (p.push (isQuis_chartPairSquare hcov e W.2)) =
      value ω W le_top (resolutionOfRes hcov p) :=
  congrFun (congrArg Subtype.val ((LinearEquiv.ofBijective _
    (bijective_detLineMap (isQuis_chartPairSquare hcov e W.2))).apply_symm_apply
      (cechValue hcov ω))) p

/-- The values are semilinear over restriction of functions. -/
theorem chartValue_smul (r : Γ(S.left, ⊤)) (ω : Γ(detCohomology f S E, ⊤)) :
    chartValue (W := W) hcov e (r • ω) = resFun (le_top : W.1 ≤ ⊤) r • chartValue (W := W) hcov e ω := by
  have h : cechValue (W := W) hcov (r • ω) = resFun (le_top : W.1 ≤ ⊤) r • cechValue (W := W) hcov ω := rfl
  show (LinearEquiv.ofBijective _ (bijective_detLineMap (isQuis_chartPairSquare hcov e W.2))).symm
    (cechValue (W := W) hcov (r • ω)) = _
  rw [h, map_smul]
  rfl

/-- Over an affine base the values of the global sections span. -/
theorem span_range_chartValue [IsAffine S.left] [(detCohomology f S E).IsQuasicoherent] :
    Submodule.span Γ(S.left, W.1) (Set.range (chartValue (W := W) hcov e)) = ⊤ := by
  rcases isEmpty_or_nonempty (Res (pairDiff E' W.1 U₀.1 U₁.1)) with h | ⟨⟨r⟩⟩
  · exact Submodule.eq_top_iff'.2 fun x => by
      rw [show x = 0 from Subtype.ext (funext fun r => isEmptyElim r)]
      exact zero_mem _
  obtain ⟨p, hp⟩ := exists_push_transition_eq_one (isQuis_chartPairSquare hcov e W.2) r
  let b := resolutionOfRes hcov p
  let ev : Γ(detCohomology f S E, W.1) →ₗ[Γ(S.left, W.1)] Γ(S.left, W.1) :=
    { toFun := fun η => value η W le_rfl b
      map_add' := fun _ _ => rfl
      map_smul' := fun t η => by
        show resFun le_rfl t * value η W le_rfl b = t * value η W le_rfl b
        rw [show resFun (le_refl W.1) t = t from DFunLike.congr_fun
          (congrArg ConcreteCategory.hom (S.left.presheaf.map_id _)) t] }
  have hev : Function.Surjective ev := fun t => by
    refine ⟨t • (show Γ(detCohomology f S E, W.1) from generator b le_rfl), ?_⟩
    refine (ev.map_smul t _).trans ?_
    have h1 : ev (show Γ(detCohomology f S E, W.1) from generator b le_rfl) = 1 := by
      have := generator_apply_self b (le_refl W.1) (W' := W) le_rfl
      rwa [Resolution.restrict_self] at this
    rw [h1, smul_eq_mul, mul_one]
  have hspan := congrArg (Submodule.map ev) (Scheme.Modules.isBaseChangeMap_res
    (detCohomology f S E) (isAffineOpen_top S.left) W.2 le_top).span_range
  rw [Submodule.map_span, Submodule.map_top, LinearMap.range_eq_top.2 hev, ← Set.range_comp]
    at hspan
  refine Submodule.map_injective_of_injective (f := (detLineEquiv r).toLinearMap)
    (detLineEquiv r).injective ?_
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range, ← hspan]
  refine congrArg (Submodule.span _) (congrArg Set.range (funext fun ω => ?_))
  show (chartValue (W := W) hcov e ω).1 r = value ω W le_top b
  rw [detLine_apply _ (p.push (isQuis_chartPairSquare hcov e W.2)) r, hp, one_mul, chartValue_push]

variable {F F' : (Total f S').Modules} [F.IsQuasicoherent] {σ : S' ⟶ S}
  {W' : S'.left.affineOpens} [Module.Projective Γ(S'.left, W'.1) Γ(F, box f S' (U₀.1 ⊓ U₁.1) W'.1)]

variable (u : (Scheme.Modules.pullback (totalMap f σ)).obj E ≅ F) (e' : F ≅ F')
  (h : W'.1 ≤ σ.left ⁻¹ᵁ W.1)
  (j : ∀ U : X.Opens, Γ(E', box f S U W.1) →+ Γ(F', box f S' U W'.1))
  (hj : ∀ (U : X.Opens) (m : Γ(E, box f S U W.1)),
    e'.hom.app _ (u.hom.app _ (pullbackSectionHom σ E h m)) = j U (e.hom.app _ m))
  (h₀ : (σ.left.appLE W.1 W'.1 h).hom.IsBaseChangeMap ((j U₀.1).prodMap (j U₁.1)))
  (h₁ : (σ.left.appLE W.1 W'.1 h).hom.IsBaseChangeMap (j (U₀.1 ⊓ U₁.1)))
  (hd : ∀ m, pairDiff F' W'.1 U₀.1 U₁.1 ((j U₀.1).prodMap (j U₁.1) m) =
    j (U₀.1 ⊓ U₁.1) (pairDiff E' W.1 U₀.1 U₁.1 m))

include hj in
omit [F.IsQuasicoherent] [Module.Projective Γ(S'.left, W'.1) Γ(F, box f S' (U₀.1 ⊓ U₁.1) W'.1)] in
/-- The image of a push of a resolution along maps of sections that match the identifications is
the push of the inverse image. -/
theorem push_mapAlong_eq (p : Res (cechDiff E W.1)) :
    (p.1.push (chartPairSquare e W.1 U₀ U₁)).mapAlong (σ.left.appLE W.1 W'.1 h).hom h₀ h₁ hd =
      (((isQuasiIso_pullback σ hcov W.2 W'.2 h
        (resolutionOfRes hcov p).isQuasiIso_self).map u).res.1).push
          (chartPairSquare e' W'.1 U₀ U₁) := by
  simp only [Approx.mapAlong, Approx.push]
  congr 1 <;> refine ext_single fun i => ?_
  · refine Eq.trans ?_
      (congrArg (chartPairSquare e' W'.1 U₀ U₁).φ₀ (ofColumns_single _ i).symm)
    erw [LinearMap.comp_apply, ofColumns_single]
    exact Prod.ext (hj U₀.1 _).symm (hj U₁.1 _).symm
  · refine Eq.trans ?_
      (congrArg (chartPairSquare e' W'.1 U₀ U₁).φ₁ (ofColumns_single _ i).symm)
    erw [LinearMap.comp_apply, ofColumns_single]
    exact (hj (U₀.1 ⊓ U₁.1) _).symm

include hj in
/-- **Values commute with base change**: for sections whose values at resolutions and at their
inverse images agree, the values at images of resolutions along maps of sections that match the
identifications are the images of the values. -/
theorem chartValue_mapAlong (ω : Γ(detCohomology f S E, ⊤))
    (ω' : Γ(detCohomology f S' F, ⊤))
    (hω : ∀ (a : Resolution E W) (b : Resolution F W'),
      b.toFrame = (a.toFrame.pullback σ h).map u.hom →
        value ω' W' le_top b = σ.left.appLE W.1 W'.1 h (value ω W le_top a))
    [Module.Projective Γ(S.left, W.1) Γ(E', box f S (U₀.1 ⊓ U₁.1) W.1)]
    (r : Res (pairDiff E' W.1 U₀.1 U₁.1)) :
    (chartValue (W := W') hcov e' ω').1 ⟨_, Approx.isQuis_mapAlong h₀ h₁ hd r.2⟩ =
      σ.left.appLE W.1 W'.1 h ((chartValue (W := W) hcov e ω).1 r) := by
  obtain ⟨p, hp⟩ := exists_push_transition_eq_one (isQuis_chartPairSquare hcov e W.2) r
  have hb : (⟨_, Approx.isQuis_mapAlong h₀ h₁ hd (p.push (isQuis_chartPairSquare hcov e W.2)).2⟩ :
      Res (pairDiff F' W'.1 U₀.1 U₁.1)) =
      ((isQuasiIso_pullback σ hcov W.2 W'.2 h (resolutionOfRes hcov p).isQuasiIso_self).map
        u).res.push (isQuis_chartPairSquare hcov e' W'.2) :=
    Subtype.ext (push_mapAlong_eq hcov e u e' h j hj h₀ h₁ hd p)
  have hr : (chartValue (W := W) hcov e ω).1 r = value ω W le_top (resolutionOfRes hcov p) :=
    (detLine_apply _ _ r).trans ((congrArg (· * _) hp).trans
      ((one_mul _).trans (chartValue_push hcov e ω p)))
  have ht : transition _ _ = (1 : Γ(S'.left, W'.1)) :=
    (transition_mapAlong h₀ h₁ hd (p.push (isQuis_chartPairSquare hcov e W.2)) r).trans
      ((congrArg _ hp).trans (map_one _))
  refine (detLine_apply _ _ _).trans ((congrArg (· * _) ht).trans ((one_mul _).trans ?_))
  rw [hb]
  exact (chartValue_push hcov e' ω' _).trans
    ((hω _ _ (by simp only [ofApprox, ofColumns_single])).trans
      (congrArg (σ.left.appLE W.1 W'.1 h) hr.symm))

end AlgebraicGeometry.DetCohomology

end
