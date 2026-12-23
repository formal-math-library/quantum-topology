/-
The Euler class of the fixed part of a torus bundle is determined by its real fibres.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.FixedMaps.RealEuler
import Canon.Lemmas.GromovWitten.Orbibundle.RealMap
import Canon.Lemmas.GromovWitten.Tangent.ChernClass
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected

/-!
# Euler classes and real fibres, with vectors that the circle fixes

The part of a torus bundle that the torus fixes has no distinguished complex structure as a real
bundle.  But its Euler class is that of an oriented real bundle over a connected orbifold.  So the
Euler class of every torus bundle depends on its fibres as real representations of the circle alone,
up to a sign.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.exists_orbibundle`: a torus bundle is an orbibundle over the
  product of the moduli spaces.
* `GromovWitten.FixedMaps.TorusBundle.eulerClass_eq_or_of_real`: bundles that the torus fixes.
* `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.eulerClass_eq_or`,
  `GromovWitten.FixedMaps.TorusBundle.HasRealFibres.eulerClass_eq_one`
-/

open Filter Finset StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- The small copy of the orbibundle of a curve bundle, with its linear coordinates. -/
theorem CurveBundle.exists_homeomorph_small_chartAt {g n m : ℕ} {ι : Type} {w : ι → ℕ}
    (V : CurveBundle g n w) (e : Fin m ≃ ι) (hw : ∀ i, 0 < w i) (hg : 2 < 2 * g + n) :
    let E := (V.reindex e).smallOrbibundle (fun _ => hw _) hg
    ∃ i : V.Total ≃ₜ E.Total, (∀ x, E.proj (i x) = toSmallModuli g n (Total.proj x)) ∧
      (∀ t x, E.scale t (i x) = i (t • x)) ∧
      ∀ C, ∃ L : (Fin m → ℂ) ≃ₗ[ℂ] V.fibre C, ∀ z,
        (E.chartAt (toSmallModuli g n (.mk C))).toFun (0, z) = i (.mk (L z)) := by
  refine ⟨(V.reindexHomeomorph e).trans ((V.reindex e).smallHomeomorph (fun _ => hw _) hg),
    fun x => ?_, fun t x => ?_, fun C => ?_⟩
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact (V.reindex e).proj_smallHomeomorph _ hg _
  · obtain ⟨C, v, rfl⟩ := Total.exists_mk x
    exact (V.reindex e).scale_smallHomeomorph _ hg t _
  · obtain ⟨A, hA⟩ := (V.reindex e).exists_chartAt_eq (fun _ => hw _) hg C
    refine ⟨A.symm, fun z => (congrArg (fun b => (V.reindex e).smallHomeomorph (fun _ => hw _) hg
      ((((V.reindex e).orbibundle (fun _ => hw _) hg).chartAt b).toFun (0, z)))
        ((toSmallModuli g n).symm_apply_apply (.mk C))).trans (congrArg _ ?_)⟩
    have h := hA (A.symm z)
    rw [A.apply_symm_apply] at h
    exact h

namespace FixedMaps.TorusBundle

section

variable {V : Type} [Fintype V] {g n : V → ℕ}

variable (g n) in
/-- The product of the moduli spaces, as a space in `Type`. -/
abbrev SmallProduct : Type :=
  ∀ j, SmallModuli (g ((Fintype.equivFin V).symm j)) (n ((Fintype.equivFin V).symm j))

variable (g n) in
/-- The homeomorphism to the copy in `Type`. -/
def toSmallProduct : (∀ v, Moduli (g v) (n v)) ≃ₜ SmallProduct g n :=
  (Homeomorph.piCongrLeft (Fintype.equivFin V).symm).symm.trans
    (.piCongrRight fun _ => toSmallModuli _ _)

/-- The vector of a fibre with given parts from the factors. -/
def ofParts (B : TorusBundle g n) (C : ∀ v, StableNodalCurve (g v) (n v)) :
    (∀ v, (B.part v).fibre (C v)) ≃ₗ[ℂ] B.fibre C where
  toFun s i := s (B.vertex i) ⟨i, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun x v i := toPart i.2 (x i)
  left_inv s := funext fun v => funext fun ⟨i, h⟩ => by
    subst h
    rfl
  right_inv _ := rfl

/-- **The orbibundle of a torus bundle**, with linear coordinates on its fibres, and the Euler class
if the torus fixes all vectors. -/
theorem exists_orbibundle (B : TorusBundle g n) (hg : ∀ v, 2 < 2 * g v + n v)
    [Nonempty (SmallProduct g n)] :
    ∃ (D r : ℕ) (chart : SmallProduct g n → OrbifoldChart D (SmallProduct g n)) (w : Fin r → ℕ)
      (P : Orbibundle chart w) (i : B.Total ≃ₜ P.Total),
      (∀ C, ∃ L : (Fin r → ℂ) ≃ₗ[ℂ] B.fibre C, ∀ z,
        (P.chartAt (toSmallProduct g n fun v => .mk (C v))).toFun (0, z) = i (.mk (L z))) ∧
      ((∀ i, B.weight i = 0) → (B.eulerClass hg).1 =
        cohomologyRingTransport ℂ (toSmallProduct g n : C(∀ v, Moduli (g v) (n v), _))
          (P.eulerOfRank.coeff 0)) := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let e' (v) := (Fintype.equivFin (Σ i : {i // B.vertex i = v}, B.coord i)).symm
  choose k hk hks L hL using fun v =>
    (B.part v).exists_homeomorph_small_chartAt (e' v) (fun _ => one_pos) (hg v)
  let P := Orbibundle.pi fun j =>
    ((B.part (e j)).reindex (e' (e j))).smallOrbibundle (fun _ => one_pos) (hg (e j))
  let i : B.Total ≃ₜ P.Total :=
    B.partsHomeomorph.trans ((Homeomorph.piCongrLeft e).symm.trans (.piCongrRight fun j => k (e j)))
  refine ⟨_, _, _, _, P, i, fun C => ⟨(piCoord _).toLinearEquiv ≪≫ₗ (.piCongrRight fun j =>
    L (e j) (C (e j))) ≪≫ₗ (.piCongrLeft ℂ (fun v => (B.part v).fibre (C v)) e) ≪≫ₗ B.ofParts C,
      fun z => funext fun j => ?_⟩, fun hw => ?_⟩
  · let s := fun j => L (e j) (C (e j)) (piCoord _ z j)
    refine Eq.trans ?_ (congrArg (k (e j)) (B.parts_mk (e.piCongrLeft _ s) (e j)).symm)
    rw [Equiv.piCongrLeft_apply_apply]
    exact hL (e j) (C (e j)) _
  · have hr : ∑ j, Fintype.card (Σ i : {i // B.vertex i = e j}, B.coord i) = B.rank := by
      rw [e.sum_comp fun v => Fintype.card (Σ i : {i // B.vertex i = v}, B.coord i)]
      simp only [Fintype.card_sigma]
      exact Fintype.sum_fiberwise B.vertex fun i => Fintype.card (B.coord i)
    obtain ⟨c, hc, h⟩ := B.exists_isChernClasses_of_weight hg hw
    have hp (x v) : (B.partsHomeomorph x v).proj = B.proj x v := Quotient.inductionOn x fun x => rfl
    have h1 := (isChernClasses_transport (p := B.proj) (toSmallProduct g n) i
      (fun a x => funext fun j => (congrArg (k (e j)) (B.parts_smul a x (e j))).trans
        (hks (e j) a _).symm)
      (fun x => funext fun j => (hk (e j) _).trans (congrArg _ (hp x (e j))))).1
        ((isChernClasses_iff_eulerOfRank P fun _ => rfl).2 fun _ => rfl)
    rw [← hr] at hc h
    rw [h, sum_eq_single_of_mem _ (self_mem_range_succ _) fun j hj hj' => ?_, Nat.sub_self,
      pow_zero, one_smul, ← (hc _).1 h1, if_pos le_rfl, Nat.sub_self]
    have := mem_range_succ_iff.1 hj
    rw [zero_pow (by omega), zero_smul]

end

section

variable {V : Type} {g n : V → ℕ} {B B' : TorusBundle g n} (δ : ∀ C, B.fibre C ≃ₗ[ℝ] B'.fibre C)
  (h1 : ∀ {C C'} (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) x, δ C' (B.map e he x) = B'.map e he (δ C x))
  (h2 : ∀ {C} {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v k, (C v).carrier → (D k v).carrier},
    (∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) → ∀ {x x₀},
      B.TendsToVector h x x₀ → B'.TendsToVector h (fun k => δ (D k) (x k)) (δ C x₀))
include h1 h2

/-- Maps of the fibres that respect the isomorphisms of the curves and converging vectors are a
continuous map of the total spaces. -/
theorem exists_totalMap [Finite V] :
    ∃ H : C(B.Total, B'.Total), ∀ C x, H (.mk x) = .mk (δ C x) := by
  classical
  have : FirstCountableTopology B.Total := B.partsHomeomorph.isInducing.firstCountableTopology
  let H : B.Total → B'.Total := Quotient.map (fun x => ⟨x.1, δ x.1 x.2⟩)
    fun _ _ ⟨e, he, h⟩ => ⟨e, he, by rw [← h, h1]⟩
  refine ⟨⟨H, continuous_iff_seqContinuous.2 fun X X₀ hX => ?_⟩, fun _ _ => rfl⟩
  obtain ⟨C, D, h, x, x₀, hD, hx, hk, rfl⟩ := exists_tendsToVector hX
  exact ((h2 hD hx).tendsto_mk hD).congr' (hk.mono fun k hk => congrArg H hk)

/-- **The Euler class of a bundle that the torus fixes** depends on the real bundle alone, up to
the orientation. -/
theorem eulerClass_eq_or_of_real [Fintype V] (hw : ∀ i, B.weight i = 0)
    (hw' : ∀ i, B'.weight i = 0) (hg : ∀ v, 2 < 2 * g v + n v) :
    B'.eulerClass hg = B.eulerClass hg ∨ B'.eulerClass hg = -B.eulerClass hg := by
  obtain ⟨H, hH⟩ := exists_totalMap δ h1 h2
  have (v : V) : PathConnectedSpace (SmallModuli (g v) (n v)) := by
    have := connectedSpace_moduli (hg v)
    have := locallyPathConnectedSpace_moduli (hg v)
    have := pathConnectedSpace_iff_connectedSpace.2 (connectedSpace_moduli (hg v))
    exact (toSmallModuli (g v) (n v)).surjective.pathConnectedSpace (toSmallModuli _ _).continuous
  obtain ⟨D, r, chart, w, P, i, hi, hP⟩ := B.exists_orbibundle hg
  obtain ⟨D', r', chart', w', P', i', hi', hP'⟩ := B'.exists_orbibundle hg
  choose L hL using hi
  choose L' hL' using hi'
  have h3 (C) : P.zero (toSmallProduct g n fun v => .mk (C v)) = i (.mk (0 : B.fibre C)) := by
    have h := P.zero_apply (toSmallProduct g n fun v => .mk (C v)) 0 (P.chartAt _).zero_mem
    rw [P.apply_zero] at h
    exact h.trans ((hL C 0).trans (by rw [map_zero]))
  have h3' (C) : P'.zero (toSmallProduct g n fun v => .mk (C v)) = i' (.mk (0 : B'.fibre C)) := by
    have h := P'.zero_apply (toSmallProduct g n fun v => .mk (C v)) 0 (P'.chartAt _).zero_mem
    rw [P'.apply_zero] at h
    exact h.trans ((hL' C 0).trans (by rw [map_zero]))
  have h4 (x : SmallProduct g n) : ∃ C : ∀ v, StableNodalCurve (g v) (n v),
      toSmallProduct g n (fun v => .mk (C v)) = x := by
    obtain ⟨x, rfl⟩ := (toSmallProduct g n).surjective x
    exact ⟨fun v => (x v).out, congrArg _ (funext fun v => Quot.out_eq (x v))⟩
  obtain ⟨C, -⟩ := h4 (Classical.arbitrary _)
  have h5 := Orbibundle.coeff_zero_eulerOfRank_eq_or (E := P) (F := P')
    ((i' : C(B'.Total, P'.Total)).comp (H.comp (i.symm : C(P.Total, B.Total))))
    (ContinuousMap.ext fun x => ?_) (fun x hx => ?_) (toSmallProduct g n fun v => .mk (C v))
    (toSmallProduct g n fun v => .mk (C v))
    ((L C).restrictScalars ℝ ≪≫ₗ δ C ≪≫ₗ (L' C).symm.restrictScalars ℝ) fun y => ?_
  · exact h5.imp (fun h => Subtype.ext ((hP' hw').trans ((congrArg _ h).trans (hP hw).symm)))
      fun h => Subtype.ext ((hP' hw').trans ((congrArg _ h).trans ((map_neg _ _).trans
        (congrArg _ (hP hw).symm))))
  · obtain ⟨C, rfl⟩ := h4 x
    change i' (H (i.symm (P.zero _))) = _
    rw [h3, h3', i.symm_apply_apply, hH, map_zero]
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨C', rfl⟩ := h4 y
    obtain ⟨x, rfl⟩ := i.surjective x
    obtain ⟨⟨C, v⟩, rfl⟩ := Quotient.exists_rep x
    have h6 := i'.injective ((h3' C').symm.trans hy)
    rw [ContinuousMap.comp_apply] at h6
    obtain ⟨e, he, h7⟩ := Quotient.exact
      (h6.trans ((congrArg H (i.symm_apply_apply _)).trans (hH C v)))
    have h8 : v = 0 := (δ C).map_eq_zero_iff.1 (h7.symm.trans (map_zero _))
    exact ⟨_, (h3 C).trans (by rw [h8]; rfl)⟩
  · change i' (H (i.symm _)) = _
    rw [hL, hL', i.symm_apply_apply, hH]
    simp

end

namespace HasRealFibres

open GromovWitten.TorusKnotBrane

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {E : NaturalRealRepresentation Γ m}
  {B B' : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} [Nonempty (AssembledMap Γ m)]
  (hg : ∀ v, 2 < 2 * (Γ.genus v : ℕ) + numPoints Γ m v)

/-- **The Euler class of a torus bundle depends on its real fibres alone**, up to the orientation,
also if the circle fixes vectors. -/
theorem eulerClass_eq_or (hB : B.HasRealFibres E) (hB' : B'.HasRealFibres E) :
    B'.eulerClass hg = B.eulerClass hg ∨ B'.eulerClass hg = -B.eulerClass hg := by
  have h1 : B'.fixed.eulerClass hg = B.fixed.eulerClass hg ∨
      B'.fixed.eulerClass hg = -B.fixed.eulerClass hg := by
    obtain ⟨-, ε, -, h2, h3⟩ := hB.fixed
    obtain ⟨-, ε', -, h2', h3'⟩ := hB'.fixed
    obtain ⟨A₀⟩ := ‹Nonempty (AssembledMap Γ m)›
    choose f i j hA using exists_isAssembly (N := numPoints Γ m) (fun _ hv => (if_neg hv).symm)
      fun v hv => A₀.isAssembly.exists_slotVertex_eq hv
    let A (C) : AssembledMap Γ m := ⟨C, f C, i C, j C, hA C⟩
    refine eulerClass_eq_or_of_real (B := B.fixed) (B' := B'.fixed)
      (fun C => (ε (A C)).symm ≪≫ₗ ε' (A C)) (fun {C C'} u hu x => ?_)
      (fun {C D k} H {x x₀} hx => ?_) (fun i => i.2) (fun i => i.2) hg
    · obtain ⟨H, hH, hi, hj⟩ := (hA C).exists_isIso (hA C') (φ := fun v => (u v).toEquiv)
        fun v _ => ⟨u v, hu v, rfl⟩
      let I : (A C).Iso (A C') := ⟨H, u, hH, hu, hi, hj⟩
      obtain ⟨y, rfl⟩ := (ε (A C)).surjective x
      rw [← h2 I y]
      simpa using h2' I y
    · refine (h3' (A := A C) (D := fun k => A (D k)) H (fun k => (ε (A (D k))).symm (x k))
        ((ε (A C)).symm x₀)).1 ((h3 H _ _).2 ?_)
      simpa using hx
  have h2 : B'.moving.eulerClass hg = B.moving.eulerClass hg ∨
      B'.moving.eulerClass hg = -B.moving.eulerClass hg := by
    have h := congrArg ((-1 : ℂ) ^ B'.moving.negativeRank • ·)
      (eulerClass_eq hB.injective_generator_moving hg hB.moving hB'.moving)
    simp only [smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul] at h
    rw [← h]
    exact (neg_one_pow_eq_or ℂ _).imp (fun h => by rw [h, one_smul])
      fun h => by rw [h, neg_one_smul]
  rw [← B.eulerClass_fixed_mul_moving, ← B'.eulerClass_fixed_mul_moving]
  obtain h1 | h1 := h1 <;> obtain h2 | h2 := h2 <;> simp [h1, h2]

/-- The Euler class of a torus bundle whose fibres vanish. -/
theorem eulerClass_eq_one (hB : B.HasRealFibres E) (hE : ∀ A, Subsingleton (E.space A)) :
    B.eulerClass hg = 1 := by
  obtain ⟨A⟩ := ‹Nonempty (AssembledMap Γ m)›
  obtain ⟨-, ε, -⟩ := hB
  have := (ε A).symm.injective.subsingleton
  have h := (B.finrank_fibre A.part).symm.trans Module.finrank_zero_of_subsingleton
  refine prod_eq_one fun i hi => ?_
  have := Fintype.card_eq_zero_iff.1 (sum_eq_zero_iff.1 h i hi)
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (map_one _)
  rw [CurveBundle.coe_eulerAt, CurveBundle.eulerPolynomial_of_isEmpty, Polynomial.eval_one]
  rfl

end HasRealFibres

end FixedMaps.TorusBundle

end GromovWitten
