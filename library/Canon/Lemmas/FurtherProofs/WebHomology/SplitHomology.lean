/-
Instanton homology modulo two of the union of two webs on both sides of a sphere.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Signed
import Canon.Lemmas.FurtherProofs.TightWeb.HopfSlice
import Canon.Lemmas.FurtherProofs.WebHomology.MarkedSlice
import Canon.Lemmas.FurtherProofs.WebHomology.SplitCrossing
import Canon.Lemmas.FurtherProofs.WebHomology.SumNeck
import Canon.Lemmas.FurtherProofs.WebHomology.TubeExchange
import Canon.Lemmas.FurtherProofs.WebHomology.TubeSum

/-!
# Homology of split webs

Two webs lie on both sides of the middle torus of the three-sphere, and the Hopf link is added to
each of them and to their union.  If the complexes modulo two of both webs have homology, then so
has that of the union: the cylinders over the orbifolds of the webs and of the Hopf link are glued
along tubes, and the result sees homology.  But the orbifold of the union divides it.

## Main results

* `FurtherProofs.WebHomology.not_isExact_of_halves`
* `FurtherProofs.WebHomology.exists_hasHomology_of_isMarked`: **split webs**.
-/

open scoped Manifold Quaternion ContDiff
open Function Set Matrix

noncomputable section

namespace FurtherProofs.WebHomology

open InstantonKnot.Join (IsCut)
open InstantonWeb (ThreeSphere)
open Orbifold SliceType TightWeb

/-- A slice which is a closed three-orbifold, up to an isomorphism of the bundle. -/
private theorem isDivision {A : Type} [TopologicalSpace A] [OrbifoldSpace (𝓡 3) A]
    {T : MetricFrame (𝓡 3) A 3} {F F₁ : QuaternionBundle T} {Y : ModTwoSlice}
    {j : OpenPartialHomeomorph (datum Y).Slice A} (hjs : j.source = univ) (hjt : j.target = univ)
    (hj : (datum Y).bundle.AgreesAlong F.toMetricBundle j) {R : A → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ x p q, R x (p * q) = R x p * R x q)
    (hF : F₁.IsCovered F.toMetricBundle (.refl A) R) :
    IsDivision (fun _ : Unit => Y) F₁ (fun _ => j) fun _ x => (R (j x)).symm where
  isCoveredAt _ x := by
    have h1 := (hF.symm.isCoveredAt (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive.symm
      (mem_univ (j x))).trans (hj.agreesAt (hjs.ge (mem_univ x))).isCoveredAt rfl
    simpa using h1
  map_mul _ x p q := by
    rw [LinearIsometryEquiv.symm_apply_eq, hR]
    simp
  bijective := by
    refine ⟨fun ⟨_, x⟩ ⟨_, z⟩ h => ?_, fun x => ?_⟩
    · obtain rfl := j.injOn (hjs.ge (mem_univ x)) (hjs.ge (mem_univ z)) h
      rfl
    · obtain ⟨z, -, rfl⟩ := j.image_source_eq_target.ge (hjt.ge (mem_univ x))
      exact ⟨⟨(), z⟩, rfl⟩

variable [OrbifoldSpace (𝓡 3) ThreeSphere] {T₀ : MetricFrame (𝓡 3) ThreeSphere 3}
  {F₀ : QuaternionBundle T₀} {U₀ : ThreeSphere → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The complex modulo two of the Hopf link is not exact. -/
private theorem exists_isDivision (h₀ : IsHopfSphere F₀ U₀) :
    ∃ (H : ModTwoSlice) (y : (datum H).Slice → ThreeSphere)
      (m : (datum H).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      IsDivision (fun _ : Unit => H) F₀ (fun _ => y) (fun _ => m) ∧ ¬ H.IsExact := by
  obtain ⟨H, y, m, p, q, χ, η, hy, hχ, hη, h⟩ := h₀.exists_floerSlice
  refine ⟨H.modTwo, y, m, ⟨hy.isCoveredAt, hy.map_mul, hy.bijective⟩, fun h1 => h ?_⟩
  obtain ⟨c, rfl⟩ := H.exists_eq_vecMul_of_isExact_modTwo H.differential_mul_self h1
    hχ.vecMul_eq_zero
  have h2 := hη.vecMul_eq_zero
  rw [vecMul_transpose] at h2
  exact (dotProduct_mulVec c _ η).symm.trans ((congrArg (c ⬝ᵥ ·) h2).trans (dotProduct_zero c))

/-- **Split webs.**  The bundle `F` over the orbifold `N` consists of one half of `FA` and one half
of `FB`, and the other halves are those of the bundle of the Hopf link.  If the complexes modulo two
of `A` and `B` are not exact, then that of `N` is not. -/
theorem not_isExact_of_halves {A B N : Type} [TopologicalSpace A] [OrbifoldSpace (𝓡 3) A]
    [TopologicalSpace B] [OrbifoldSpace (𝓡 3) B] [TopologicalSpace N] [OrbifoldSpace (𝓡 3) N]
    (h₀ : IsHopfSphere F₀ U₀) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} {TB : MetricFrame (𝓡 3) B 3}
    {FB : QuaternionBundle TB} {TN : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle TN}
    {a : A ≃ₜ ThreeSphere} {b : B ≃ₜ ThreeSphere} {d : N ≃ₜ ThreeSphere}
    (hA₀ : ∀ x, -ε < torusHeight (a x) → FA.AgreesAt F₀.toMetricBundle a x)
    (hB₀ : ∀ x, torusHeight (b x) < ε → FB.AgreesAt F₀.toMetricBundle b x)
    (hA : ∀ x, torusHeight (a x) < ε → FA.AgreesAt F.toMetricBundle (fun x => d.symm (a x)) x)
    (hB : ∀ x, -ε < torusHeight (b x) → FB.AgreesAt F.toMetricBundle (fun x => d.symm (b x)) x)
    -- the complexes
    {NA NB K : ModTwoSlice} {yA : (datum NA).Slice → A} {yB : (datum NB).Slice → B}
    {y : (datum K).Slice → N} {mA mB m}
    (hyA : IsDivision (fun _ : Unit => NA) FA (fun _ => yA) fun _ => mA) (hNA : ¬ NA.IsExact)
    (hyB : IsDivision (fun _ : Unit => NB) FB (fun _ => yB) fun _ => mB) (hNB : ¬ NB.IsExact)
    (hy : IsDivision (fun _ : Unit => K) F (fun _ => y) fun _ => m) : ¬ K.IsExact := by
  have := a.symm.compactSpace
  have := b.symm.compactSpace
  choose e hes _ he hee hec using h₀.exists_exchange
  obtain ⟨α, hα, hα'⟩ := exists_between hε
  obtain ⟨β, hαβ, hβ⟩ := exists_between hα'
  have hβ1 : β < 1 := hβ.trans hε1
  -- large times
  obtain ⟨R, hR, hRh⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ b, ∀ p : ℝ × ThreeSphere, R < |p.1| →
      tubeHeight b p < -β := by
    have h1 (b : Bool) : ∃ R : ℝ, ∀ p : ℝ × ThreeSphere, R < |p.1| → tubeHeight b p < -β := by
      obtain ⟨R, hR⟩ :=
        ((isCompact_tubeHeight b (neg_lt_neg hβ1)).image continuous_fst).isBounded.exists_norm_le
      exact ⟨R, fun p hp => not_le.1 fun h => (hR p.1 ⟨p, h, rfl⟩).not_gt hp⟩
    choose R hR using h1
    refine ⟨max 1 (max (R false) (R true)), le_max_left _ _, fun b p hp =>
      hR b p (lt_of_le_of_lt ?_ hp)⟩
    cases b
    exacts [(le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)]
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hfar {X : Type} {z : ℝ × X} {C : Set (ℝ × X)} (hz : z ∈ C)
      (hC : C ∈ ({{z | z.1 < -R}, {z | R < z.1}} : Set (Set (ℝ × X)))) : R < |z.1| := by
    obtain rfl | rfl := hC
    · exact lt_abs.2 (.inr (lt_neg.1 hz))
    · exact lt_abs.2 (.inl hz)
  have hft (p : ℝ × ThreeSphere) : tubeHeight false p + tubeHeight true p ≤ 0 := by
    have h1 := tubeHeight_le false p
    have h2 := tubeHeight_le true p
    simp only [cond_false, cond_true] at h1 h2
    linarith
  -- the cylinders
  obtain ⟨H, y₀, m₀, hy₀, hH⟩ := exists_isDivision h₀
  have sA := hyA.seesHomology hNA hR0
  have sB := hyB.seesHomology hNB hR0
  have sE := hy₀.seesHomology hH hR0
  -- the first sum
  obtain ⟨M₁, _, _, _, T₁, F₁, jA, jE, hjA, hjE, hFA, hFE, hM₁, hj₁, s₁⟩ :=
    exists_tubeSum (b := false) (i := .refl (ℝ × ThreeSphere)) h₀ (hes false) (he false)
      (fun p hp => ⟨(hee false p hp).1, (hee false p hp).2.1⟩) hα hαβ hβ1 a
      (fun x hx => hA₀ x ((neg_lt_neg hβ).trans hx)) (.refl F₀.cylinder.toMetricBundle)
      (subset_univ _) sA sE (fun C hC z hz => (hRh false (z.1, a z.2) (hfar (z := z) hz hC)).le)
      fun C hC => disjoint_left.2 fun z hz ⟨q, (hq : α < _), hqz⟩ => by
        obtain rfl : q = z := hqz
        linarith [hRh false q (hfar hz hC)]
  replace hjE : jE.source = {p | tubeHeight false p < β} := by
    rw [hjE]
    refine ext fun p => ⟨fun h => ?_, ?_⟩
    · show tubeHeight false p < β
      exact not_le.1 fun h1 => h ⟨p, h1, rfl⟩
    · rintro (h : _ < β) ⟨q, hq, rfl⟩
      exact h.not_ge hq
  have hiE : {p | α < tubeHeight true p} ⊆ jE.source := fun p (hp : α < _) => by
    rw [hjE]
    show _ < β
    linarith [hft p]
  -- both tubes are disjoint
  have hAE {z : ℝ × A} (hz : z ∈ jA.source) {q : ℝ × ThreeSphere} (hq : α < tubeHeight true q) :
      jA z ≠ jE q := fun h => by
    obtain ⟨h1, rfl⟩ := (hj₁ z hz _ (hiE hq)).1 h
    have h2 : tubeHeight false (z.1, a z.2) < -α := hjA.le hz
    have h3 := (hee false (z.1, a z.2) (by
      rw [hes]
      show |tubeHeight false _| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩)).1
    have h4 : α < tubeHeight true (e false (z.1, a z.2)) := hq
    linarith [hft (e false (z.1, a z.2))]
  -- the second sum
  obtain ⟨M, _, _, _, T, G, jB, k, hjB, hk, hGB, hGk, hM, hj, s⟩ :=
    exists_tubeSum (b := true) (i := jE) h₀ (hes true) (he true)
      (fun p hp => ⟨(hee true p hp).1, (hee true p hp).2.1⟩) hα hαβ hβ1 b
      (fun x hx => hB₀ x ((neg_lt_neg_iff.1 hx).trans hβ)) hFE hiE sB s₁
      (fun C hC z hz => (hRh true (z.1, b z.2) (hfar (z := z) hz hC)).le)
      fun C hC => disjoint_left.2 fun x hx ⟨q, (hq : α < _), hqx⟩ => by
        obtain ⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩ := hC
        · obtain ⟨z, hz, rfl⟩ := hx
          refine hAE (hjA.ge ?_) hq hqx.symm
          show _ < -α
          linarith [hRh false (z.1, a z.2) (hfar (z := z) hz hC)]
        · obtain ⟨z, hz, rfl⟩ := hx
          have h1 := hfar hz hC
          have h2 : z ∈ jE.source := hjE.ge (by show _ < β; linarith [hRh false z h1])
          obtain rfl := jE.injOn (hiE hq) h2 hqx
          linarith [hRh true q h1]
  have hBE {p : ℝ × B} (hp : p ∈ jB.source) (h1 : -β < tubeHeight true (p.1, b p.2)) :
      α < tubeHeight true (e true (p.1, b p.2)) := by
    have h2 : tubeHeight true (p.1, b p.2) < -α := hjB.le hp
    rw [(hee true (p.1, b p.2) (by
      rw [hes]
      show |tubeHeight true _| < 1
      exact abs_lt.2 ⟨by linarith, by linarith⟩)).1]
    linarith
  have hkA : (jA.trans k).source = {p | tubeHeight false (p.1, a p.2) < -α} := by
    rw [← hjA]
    refine inter_eq_left.2 fun z hz => hk.ge ?_
    rintro ⟨q, hq, hqz⟩
    exact hAE hz (hαβ.trans_le hq) hqz.symm
  have hkE : (jE.trans k).source = {p | ∀ b, tubeHeight b p < β} := by
    refine ext fun p => ⟨fun ⟨h1, h2⟩ b => ?_, fun h => ?_⟩
    · cases b
      · exact hjE.le h1
      · exact not_le.1 fun h3 => hk.le h2 ⟨p, h3, rfl⟩
    · have h1 : p ∈ jE.source := hjE.ge (h false)
      refine ⟨h1, hk.ge ?_⟩
      rintro ⟨q, hq, hqp⟩
      obtain rfl := jE.injOn (hiE (hαβ.trans_le hq)) h1 hqp
      exact (h true).not_ge hq
  -- the union of the two webs
  obtain ⟨D, W, W', hD, hW, hWA, hWB, hWE⟩ := exists_sumNeck h₀
    (fun b => ⟨hes b, he b, hee b, hec b⟩) hA₀ hA hB hα hαβ hβ hε1 hkA hjB hkE (hFA.trans hGk)
    hGB (hFE.trans hGk)
    (fun p hp q hq => (k.injOn.eq_iff hp.2 hq.2).trans (hj₁ p hp.1 q hq.1))
    (fun p hp q hq => (hj p hp _ hq.2).trans (and_congr_right fun h1 =>
      jE.injOn.eq_iff (hiE (hBE hp h1)) hq.1)) (disjoint_left.2 fun x hx hx' => by
      obtain ⟨z, hz, rfl⟩ := (jA.trans k).image_source_eq_target.ge hx
      obtain ⟨p, hp, h1⟩ := jB.image_source_eq_target.ge hx'
      obtain ⟨h2, h3⟩ := (hj p hp (jA z) hz.2).1 h1
      exact hAE hz.1 (hBE hp h2) h3.symm) (eq_univ_of_forall fun x => by
      obtain h1 | h1 := hM.ge (mem_univ x)
      · exact .inr h1
      · exact .inl ((hM₁.ge (mem_univ (k.symm x))).imp (fun h2 => ⟨h1, h2⟩) fun h2 => ⟨h1, h2⟩))
  -- the neck
  have := K.connectedSpace
  have hDs {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (x : N) : (t + 0, x) ∈ D.source := by
    rw [add_zero, hW.source_eq ()]
    exact ⟨ht, mem_univ _⟩
  obtain ⟨c, hc, hcs, hcm⟩ := exists_piece hD (hy.isCoveredAt ()) (hy.map_mul ())
    (hy.bijective.1.comp (sigma_mk_injective (i := ()))) isOpen_Ioo fun t ht x => hDs ht x
  have hyr : range (fun x => c (0, x)) = range fun x => D (0, x) := by
    have h1 : Surjective y := fun x => let ⟨⟨_, z⟩, hz⟩ := hy.bijective.2 x; ⟨z, hz⟩
    rw [← h1.range_comp]
    exact congrArg range (funext fun x => (hc _).trans (by rw [add_zero]; rfl))
  have hcut : IsCut (fun _ : Unit => c) (fun k => k.elim :
      ∀ k, OpenPartialHomeomorph (ℝ × (datum (noSlice k : ModTwoSlice)).Slice) M) W W' := {
    isOpen_left := hW.isOpen_left
    isOpen_right := hW.isOpen_right
    disjoint := hW.disjoint
    compl_eq := by
      rw [hW.compl_eq]
      simp [hyr]
    source_eq := fun _ => hcs.trans prod_univ.symm
    source_eq' := fun k => k.elim
    mem_left := fun _ t x h1 h2 => by
      rw [hc, add_zero]
      exact hW.mem_left () t _ h1 h2
    mem_right := fun _ t x h1 h2 => by
      rw [hc, add_zero]
      exact hW.mem_right () t _ h1 h2
    mem_right' := fun k => k.elim
    mem_left' := fun k => k.elim }
  have hct : c.target ⊆ D.target := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := c.image_source_eq_target.ge hx
    exact hc p ▸ D.map_source (hDs (hcs.le hp) _)
  -- the ends
  have hα' {t : ℝ} (ht : t < -β) : t < -α := ht.trans (neg_lt_neg hαβ)
  have hend {X : Type} [TopologicalSpace X] {j : OpenPartialHomeomorph (ℝ × X) M} {S S' : Set M}
      (h : ∀ p ∈ j.source, (p.1 ≤ -1 → j p ∈ S \ D.target) ∧ (1 ≤ p.1 → j p ∈ S' \ D.target))
      (hs : ∀ p : ℝ × X, R < |p.1| → p ∈ j.source) {C : Set (ℝ × X)}
      (hC : C ∈ ({{z | z.1 < -R}, {z | R < z.1}} : Set (Set (ℝ × X)))) :
      j '' C ⊆ S \ c.target ∨ j '' C ⊆ S' \ c.target := by
    obtain rfl | rfl := id hC
    · refine .inl (image_subset_iff.2 fun z (hz : z.1 < -R) => ?_)
      exact sdiff_subset_sdiff_right hct ((h z (hs z (hfar hz hC))).1 (by linarith))
    · refine .inr (image_subset_iff.2 fun z (hz : R < z.1) => ?_)
      exact sdiff_subset_sdiff_right hct ((h z (hs z (hfar hz hC))).2 (by linarith))
  refine s.not_isExact hcm hcut ?_
  rintro _ (⟨C, hC, rfl⟩ | ⟨_, ⟨C, hC, rfl⟩ | ⟨C, hC, rfl⟩, rfl⟩)
  · exact hend hWB (fun p hp => hjB.ge (hα' (hRh true (p.1, b p.2) hp))) hC
  · rw [← image_comp]
    exact hend hWA (fun p hp => hkA.ge (hα' (hRh false (p.1, a p.2) hp))) hC
  · rw [← image_comp]
    exact (hend hWE (fun p hp => hkE.ge fun b => (hα' (hRh b p hp)).trans (by linarith)) hC).symm

/-- **Split webs.**  The web `K₁` lies below the torus, the web `K₂` above.  If the bundles of both
have homology, then so has a bundle of the union, which is twisted where these are. -/
theorem exists_hasHomology_of_isMarked {A B N : Type} [TopologicalSpace A] [ChartedSpace Space A]
    [IsManifold (𝓡 3) ∞ A] [OrbifoldSpace (𝓡 3) A] [TopologicalSpace B] [ChartedSpace Space B]
    [IsManifold (𝓡 3) ∞ B] [OrbifoldSpace (𝓡 3) B] [TopologicalSpace N] [ChartedSpace Space N]
    [IsManifold (𝓡 3) ∞ N] [OrbifoldSpace (𝓡 3) N] (h₀ : IsHopfSphere F₀ U₀)
    {oA : Manifold.Orientation (𝓡 3) A} {oB : Manifold.Orientation (𝓡 3) B}
    {o : Manifold.Orientation (𝓡 3) N} (a : A ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (b : B ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (d : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere)
    (hao : oA.Preserves (Manifold.sphereOrientation 3) a)
    (hbo : oB.Preserves (Manifold.sphereOrientation 3) b)
    (hdo : o.Preserves (Manifold.sphereOrientation 3) d) {K₁ V₁ K₂ V₂ : Set ThreeSphere}
    (hA : IsBifold (a ⁻¹' (K₁ ∪ hopfLink)) (a ⁻¹' V₁))
    (hB : IsBifold (b ⁻¹' (K₂ ∪ hopfLink)) (b ⁻¹' V₂))
    (hN : IsBifold (d ⁻¹' (K₁ ∪ K₂ ∪ hopfLink)) (d ⁻¹' (V₁ ∪ V₂))) (hV : (V₁ ∪ V₂).Finite)
    (hV₁ : V₁ ⊆ K₁) (hV₂ : V₂ ⊆ K₂) {δ : ℝ} (hδ : 0 < δ)
    -- the orbifolds agree below and above
    (ha : ∀ x, torusHeight (a x) < δ →
      OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (a x)) x)
    (ha' : ∀ x, -δ < torusHeight (a x) → OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) a x)
    (hb : ∀ x, torusHeight (b x) < δ → OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) b x)
    (hb' : ∀ x, -δ < torusHeight (b x) →
      OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) (fun x => d.symm (b x)) x)
    -- the bundles and the balls of the great circles
    {φ φ₁ φ₂ : OpenPartialHomeomorph ThreeSphere Space} (hφ : IsGreatBall (K₁ ∪ K₂) φ)
    (hφ₁ : IsGreatBall K₁ φ₁) (hφ₂ : IsGreatBall K₂ φ₂)
    (hφφ₁ : ∀ x, x ∈ unitPart φ ∨ -δ < torusHeight x → x ∈ unitPart φ₁)
    (hφφ₂ : ∀ x, x ∈ unitPart φ ∨ torusHeight x < δ → x ∈ unitPart φ₂)
    {TA : MetricFrame (𝓡 3) A 3} {FA : QuaternionBundle TA} (hTA : TA.IsOver oA)
    (hFA : IsMarked FA (a.toHomeomorph.toOpenPartialHomeomorph.trans φ₁)) (hFA' : HasHomology FA)
    {TB : MetricFrame (𝓡 3) B 3} {FB : QuaternionBundle TB} (hTB : TB.IsOver oB)
    (hFB : IsMarked FB (b.toHomeomorph.toOpenPartialHomeomorph.trans φ₂)) (hFB' : HasHomology FB) :
    ∃ (T : MetricFrame (𝓡 3) N 3) (F : QuaternionBundle T), T.IsOver o ∧
      (∀ x, torusHeight (a x) < 0 → FA.toMetricBundle.IsTwistedAt x →
        F.toMetricBundle.IsTwistedAt (d.symm (a x))) ∧
      (∀ x, 0 < torusHeight (b x) → FB.toMetricBundle.IsTwistedAt x →
        F.toMetricBundle.IsTwistedAt (d.symm (b x))) ∧
      IsMarked F (d.toHomeomorph.toOpenPartialHomeomorph.trans φ) ∧ HasHomology F := by
  obtain ⟨FA₁, RA, FB₁, RB, T, F, ε, hε, hε1, hRA, hRA', hRB, hRB', hA₀, hB₀, hA₁, hB₁, hT, htA,
    htB, hF⟩ := exists_halves_of_isMarked h₀ a b d hao hbo hdo hA hB hN hV₁ hV₂ hδ ha ha' hb hb'
      hφ hφ₁ hφ₂ hφφ₁ hφφ₂ hTA hFA hTB hFB
  refine ⟨T, F, hT, htA, htB, hF, ?_⟩
  obtain ⟨YA, jA, hjA, hjA', hYA, hYA'⟩ := hFA'
  obtain ⟨YB, jB, hjB, hjB', hYB, hYB'⟩ := hFB'
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have := d.toHomeomorph.symm.t2Space
  have := d.toHomeomorph.symm.compactSpace
  have := d.toHomeomorph.symm.surjective.connectedSpace d.toHomeomorph.symm.continuous
  obtain ⟨Y, j, hj, hj', hY⟩ := hF.exists_modTwoSlice hN (hV.preimage d.injective.injOn)
    fun x hx => ⟨hφ.closedBall_subset hx, mem_univ _⟩
  exact ⟨Y, j, hj, hj', hY, not_isExact_of_halves h₀ hε hε1 (a := a.toHomeomorph)
    (b := b.toHomeomorph) (d := d.toHomeomorph) hA₀ hB₀ hA₁ hB₁ (isDivision hjA hjA' hYA hRA hRA')
    hYA' (isDivision hjB hjB' hYB hRB hRB') hYB' (isDivision hj hj' hY (fun _ _ _ => rfl)
      (MetricBundle.AgreesAlong.refl F.toMetricBundle).isCovered)⟩

end FurtherProofs.WebHomology
