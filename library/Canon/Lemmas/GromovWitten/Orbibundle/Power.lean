/-
Changes of the action of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Vanishing
import Canon.Lemmas.OpenCochains.PowerMap
import Canon.Lemmas.RelativeCohomology.BundlePullback

/-!
# Changes of the action

A map that turns the action of a number into that of its power `k`, or of its conjugate, multiplies
the parameter by `k`, or by `-1`.

## Main results

* `GromovWitten.map_euler_of_mul`: the Euler class of a character and multiplicative maps of the
  fibres.
* `GromovWitten.borelPullback_stretch_of_pow`, `GromovWitten.borelPullback_stretch_of_conj`.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon OpenCochains Polynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {θ : C(ℂ, ℂ)} (hθ : MapsTo θ ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ)) (h0 : θ 0 = 0)
  (hmul : ∀ z w, θ (z * w) = θ z * θ w) {c : ℂ}
  (hc : relativeCohomology.map ℂ ℂ 2 θ hθ (complexClass ℂ) = c • complexClass ℂ)

include h0 hmul hc in
/-- **The Euler class of a character and multiplicative maps of the fibres**: an equivariant map
along a homomorphism that turns one character into the values of `θ` on the other pulls the Euler
class back to a multiple, by the degree of `θ`. -/
theorem map_euler_of_mul {G G' Q Q' : Type} [Group G] [Group G'] [TopologicalSpace Q]
    [TopologicalSpace Q'] [MulAction G Q] [MulAction G' Q'] [ContinuousConstSMul G Q]
    [ContinuousConstSMul G' Q'] {K : Subgroup G} {K' : Subgroup G'} {χ : K →* ℂˣ} {χ' : K' →* ℂˣ}
    (F : CharacterFrame Q K χ) (F' : CharacterFrame Q' K' χ') (φ : K' →* K)
    (hφ : ∀ k, (χ (φ k) : ℂ) = θ (χ' k)) (g : C(Q', Q))
    (hg : ∀ (k : K') x, g (k • x) = φ k • g x) :
    singularCohomologyB.map ℂ ℂ 2 (CharacterFrame.orbitSpaceLift φ g hg) (F.euler ℂ) =
      c • F'.euler ℂ := by
  let Φ : C(CharacterLine K' χ' Q', CharacterLine K χ Q) :=
    ⟨Quotient.lift (fun a : Q' × ℂ => characterLineMk (g a.1, θ a.2)) fun a b ⟨k, h1, h2⟩ =>
      characterLineMk_eq_iff.2 ⟨φ k, by rw [← h1, hg], by rw [hφ, ← hmul, h2]⟩,
      (characterLineMk.continuous.comp ((g.continuous.comp continuous_fst).prodMk
        (θ.continuous.comp continuous_snd))).quotient_lift _⟩
  have hΦ : MapsTo Φ (offZero Q' K' χ') (offZero Q K χ) := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_offZero_iff.2 (hθ ha)
  -- the map on a fibre
  have hfib : ∀ i (y : ↥(F'.lineAtlas.U i)), ∃ (j : ℕ) (x : ↥(F.lineAtlas.U j)) (b : ℂ), b ≠ 0 ∧
      Φ.comp (F'.lineAtlas.fibre i y) = (F.lineAtlas.fibre j x).comp ((scalarMap b).comp θ) ∧
        x.1 = CharacterFrame.orbitSpaceLift φ g hg y.1 := by
    rintro i ⟨u, hu⟩
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective u
    obtain ⟨j, hj⟩ := mem_iUnion.1 (F.cover.symm ▸ mem_univ (g x) : g x ∈ ⋃ j, F.domain j)
    have hx : θ (F'.toFun i x) ≠ 0 := hθ (F'.ne_zero i x (F'.mem_base_iff.1 hu))
    have hgx : F.toFun j (g x) ≠ 0 := F.ne_zero j _ hj
    refine ⟨j, ⟨toOrbitSpace K (g x), F.mem_base_iff.2 hj⟩, θ (F'.toFun i x) / F.toFun j (g x),
      div_ne_zero hx hgx, ContinuousMap.ext fun z => ?_, rfl⟩
    refine (congrArg Φ (F'.chartFun_toOrbitSpace hu z)).trans ?_
    refine Eq.trans ?_ (F.chartFun_toOrbitSpace (F.mem_base_iff.2 hj) _).symm
    change characterLineMk (g x, θ (z * F'.toFun i x)) =
      characterLineMk (g x, θ (F'.toFun i x) / F.toFun j (g x) * θ z * F.toFun j (g x))
    rw [mul_right_comm, div_mul_cancel₀ _ hgx, hmul, mul_comm]
  have hthom : relativeCohomology.map ℂ ℂ 2 Φ hΦ (F.lineAtlas.thomClass ℂ) =
      c • F'.lineAtlas.thomClass ℂ := by
    refine sub_eq_zero.1 (add_eq_right.1 (F'.lineAtlas.eq_thomClass fun i y => ?_))
    obtain ⟨j, x, b, hb, h, -⟩ := hfib i y
    have hm : MapsTo ((scalarMap b).comp θ) ({0}ᶜ : Set ℂ) ({0}ᶜ : Set ℂ) :=
      (mapsTo_scalarMap hb).comp hθ
    have hm' : MapsTo ((F.lineAtlas.fibre j x).comp ((scalarMap b).comp θ)) ({0}ᶜ : Set ℂ)
      (offZero Q K χ) := (F.lineAtlas.mapsTo_fibre j x).comp hm
    have hΦ' : MapsTo (Φ.comp (F'.lineAtlas.fibre i y)) ({0}ᶜ : Set ℂ) (offZero Q K χ) :=
      hΦ.comp (F'.lineAtlas.mapsTo_fibre i y)
    rw [map_add, map_sub, map_smul, F'.lineAtlas.map_fibre_thomClass,
      relativeCohomology.map_map ℂ ℂ 2 _ _ _ _ _ hΦ',
      relativeCohomology.map_congr ℂ ℂ 2 hΦ' hm' h,
      ← relativeCohomology.map_map ℂ ℂ 2 _ _ (F.lineAtlas.mapsTo_fibre j x) hm,
      F.lineAtlas.map_fibre_thomClass,
      ← relativeCohomology.map_map ℂ ℂ 2 _ _ (mapsTo_scalarMap hb) hθ,
      map_mul_complexClass ℂ hb, hc, sub_self, zero_add]
  have hzero : Φ.comp F'.lineAtlas.zeroSection =
      F.lineAtlas.zeroSection.comp (CharacterFrame.orbitSpaceLift φ g hg) := by
    ext u
    obtain ⟨i, hi⟩ := mem_iUnion.1
      (F'.lineAtlas.cover.symm ▸ mem_univ u : u ∈ ⋃ i, F'.lineAtlas.U i)
    obtain ⟨j, x, b, -, h, hx⟩ := hfib i ⟨u, hi⟩
    have h' : Φ (F'.lineAtlas.fibre i ⟨u, hi⟩ 0) = F.lineAtlas.fibre j x (b * θ 0) :=
      congrFun (congrArg (⇑) h) 0
    rw [h0, mul_zero] at h'
    refine (congrArg Φ (F'.lineAtlas.zeroSection_apply i ⟨u, hi⟩)).trans (h'.trans ?_)
    exact (F.lineAtlas.zeroSection_apply j x).symm.trans (congrArg F.lineAtlas.zeroSection hx)
  have h := congrArg (fun c => singularCohomologyB.map ℂ ℂ 2 F'.lineAtlas.zeroSection
    (relativeCohomology.forget ℂ _ ℂ _ 2 c)) hthom
  rw [relativeCohomology.forget_map, singularCohomologyB.map_map, hzero, map_smul, map_smul,
    ← singularCohomologyB.map_map, ← Quotient.out_eq (F.lineAtlas.thomClass ℂ),
    ← Quotient.out_eq (F'.lineAtlas.thomClass ℂ)] at h
  exact h

variable {B P P' : Type} [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace P']
  [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P] [MulAction (Unit → ℂˣ) P']
  [ContinuousSMul (Unit → ℂˣ) P'] {p : C(P, B)} (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = p x)
  {p' : C(P', B)} (hp' : ∀ (t : Unit → ℂˣ) x, p' (t • x) = p' x) (g : C(P', P))
  (h : ∀ x, p (g x) = p' x) {f : (ComplexCohomology B)[X]}

include h0 hmul hc h in
/-- A map that turns the action into that of the values of a homomorphism `φ`. -/
theorem borelPullback_stretch {φ : ℂˣ →* ℂˣ} (hφ : ∀ t, (φ t : ℂ) = θ t)
    (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = (fun i => φ (t i)) • g x) (σ : C(NonzeroSeq, NonzeroSeq))
    (hσ : ∀ (t : ℂˣ) v, σ (t • v) = φ t • σ v) (hf : borelPullback p hp f = 0) :
    borelPullback p' hp' (stretch B c f) = 0 := by
  let ψ : (⊤ : Subgroup (Unit → ℂˣ)) →* (⊤ : Subgroup (Unit → ℂˣ)) :=
    { toFun := fun t => ⟨fun i => φ (t.1 i), Subgroup.mem_top _⟩
      map_one' := Subtype.ext (funext fun _ => map_one φ)
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul φ _ _) }
  let G : C(P' × (Unit → NonzeroSeq), P × (Unit → NonzeroSeq)) :=
    ⟨fun x => (g x.1, fun i => σ (x.2 i)), by fun_prop⟩
  have hG : ∀ (t : (⊤ : Subgroup (Unit → ℂˣ))) x, G (t • x) = ψ t • G x := fun t x =>
    Prod.ext (hg t.1 x.1) (funext fun i => hσ (t.1 i) (x.2 i))
  let Γ : C(HomotopyQuotient Unit P', HomotopyQuotient Unit P) :=
    CharacterFrame.orbitSpaceLift ψ G hG
  have key : (ComplexCohomology.pullback Γ).toRingHom.comp (borelPullback p hp) =
      (borelPullback p' hp').comp (stretch B c) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change ComplexCohomology.pullback Γ (borelPullback p hp (C a)) =
        borelPullback p' hp' (stretch B c (C a))
      rw [stretch, eval₂RingHom'_apply, eval₂_C, borelPullback_C, borelPullback_C]
      refine (singularCohomologyRingMap_map _ _ _ _).trans
        (congrArg (fun k => ComplexCohomology.pullback k a) ?_)
      ext z
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective z
      exact h x.1
    · change ComplexCohomology.pullback Γ (borelPullback p hp X) =
        borelPullback p' hp' (stretch B c X)
      rw [stretch, eval₂RingHom'_apply, eval₂_X, map_mul, borelPullback_C, borelPullback_X,
        borelPullback_X, map_smul, map_one, smul_one_mul, ComplexCohomology.of,
        ComplexCohomology.of, ← map_smul, DirectSum.lof_eq_of, DirectSum.lof_eq_of]
      exact (singularCohomologyRingMap_of _ _ _ _).trans
        (congrArg _ (map_euler_of_mul hθ h0 hmul hc _ _ ψ (fun t => hφ (t.1 ())) G hG))
  exact (RingHom.congr_fun key f).symm.trans
    ((congrArg (ComplexCohomology.pullback Γ) hf).trans (map_zero _))

include h in
/-- **A map that turns the action into that of the powers.** -/
theorem borelPullback_stretch_of_pow {k : ℕ} (hk : 0 < k)
    (hg : ∀ (t : Unit → ℂˣ) x, g (t • x) = t ^ k • g x) (hf : borelPullback p hp f = 0) :
    borelPullback p' hp' (stretch B k f) = 0 :=
  borelPullback_stretch (mapsTo_powMap k) (zero_pow hk.ne') (fun z w => mul_pow z w k)
    ((map_pow_complexClass ℂ k).trans (Nat.cast_smul_eq_nsmul ℂ _ _).symm) hp hp' g h
    (φ := powMonoidHom k) (fun t => Units.val_pow_eq_pow_val t k) hg
    ⟨fun v => ⟨v.1 ^ k, fun h' => v.2 (BoundedContinuousFunction.ext fun i =>
      eq_zero_of_pow_eq_zero (DFunLike.congr_fun h' i))⟩, by fun_prop⟩
    (fun t v => Subtype.ext (smul_pow (t : ℂ) v.1 k)) hf

include h in
/-- **A map that turns the action into that of the conjugates.** -/
theorem borelPullback_stretch_of_conj (hg : ∀ (t : Unit → ℂˣ) x,
      g (t • x) = (fun i => Units.map (starRingEnd ℂ).toMonoidHom (t i)) • g x)
    (hf : borelPullback p hp f = 0) : borelPullback p' hp' (stretch B (-1) f) = 0 :=
  borelPullback_stretch mapsTo_conjMap (map_zero (starRingEnd ℂ)) (map_mul (starRingEnd ℂ))
    ((map_conj_complexClass ℂ).trans (neg_one_smul ℂ _).symm) hp hp' g h (fun t => rfl) hg
    ⟨fun v => ⟨star v.1, star_ne_zero.2 v.2⟩, by fun_prop⟩
    (fun t v => Subtype.ext (star_smul (t : ℂ) v.1)) hf

end GromovWitten
