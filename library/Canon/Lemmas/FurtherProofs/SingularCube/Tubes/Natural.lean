/-
The maps of a neck commute with the maps of surfaces which stand still near it.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OverManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between
import Canon.Lemmas.FurtherProofs.SingularCube.Tubes.OuterNumbers
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckPassage

/-!
# Necks and surfaces

All links on a ground are the same over its region, so a neck over the region lies in the cylinders
over all of them.

## Main result

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_apply_outside`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold.Ground.LinkSlice

open InstantonKnot.Join (earlyEnd lateEnd)
open OrbifoldSpace SkeinTriangle

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}
  {E : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4} {F : QuaternionBundle T}
  {K K' : G.LinkSlice FloerSlice} {a b : ℝ} {u : ℝ × Y → ℝ}

/-- Over the point `p` the bundle `F` is the cylinder over the link `K`. -/
private def IsStillAt (F : QuaternionBundle T) (K : G.LinkSlice FloerSlice)
    (p : ℝ × K.slice.Space) : Prop :=
  K.slice.frame.cylinder.AgreesAt T (Prod.map id K.point) p ∧
    K.slice.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id K.point) p

/-- **Bundles which stand still** before and after the surface moves. -/
private theorem exists_isTotal_isStillAt (hab : a < b) (hE : G.IsTrack E a b K.link K'.link) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold E) 4)
      (F : QuaternionBundle T), G.IsTotal F ∧ (∀ p, p.1 ≤ a → IsStillAt F K p) ∧
        ∀ p, b ≤ p.1 → IsStillAt F K' p := by
  obtain ⟨S, B, hB, hKB⟩ := K.isSlice
  obtain ⟨S', B', hB', hKB'⟩ := K'.isSlice
  obtain ⟨T, F, hF, hT⟩ := Ground.exists_isTotal_agreesAt hE.region (κ := Bool)
    (C := Bool.rec K.link K'.link) (S := Bool.rec S S') (B := Bool.rec B B') (Bool.rec hB hB')
    (A := Bool.rec (Iic a ×ˢ univ) (Ici b ×ˢ univ))
    (Bool.rec (isClosed_Iic.prod isClosed_univ) (isClosed_Ici.prod isClosed_univ))
    (Bool.rec hE.early hE.late) (by
      have h1 : Disjoint (Iic a ×ˢ univ : Set (ℝ × Y)) (Ici b ×ˢ univ) :=
        disjoint_left.2 fun p hp hp' => hab.not_ge (hp'.1.trans hp.1)
      rintro (_ | _) (_ | _) h
      exacts [(h rfl).elim, h1, h1.symm, (h rfl).elim])
  refine ⟨T, F, hF, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 := hT false (p.1, K.point p.2) ⟨hp, trivial⟩
    exact ⟨MetricFrame.AgreesAt.comp (T' := S.cylinder) (a := Prod.map id K.point) h1
      ((hKB p.2).1.prodMap p.1), MetricBundle.AgreesAt.comp (F' := B.cylinder.toMetricBundle)
        (a := Prod.map id K.point) (hB.agreesAt_cylinder hF h1) ((hKB p.2).2.prodMap p.1)⟩
  · have h1 := hT true (p.1, K'.point p.2) ⟨hp, trivial⟩
    exact ⟨MetricFrame.AgreesAt.comp (T' := S'.cylinder) (a := Prod.map id K'.point) h1
      ((hKB' p.2).1.prodMap p.1), MetricBundle.AgreesAt.comp (F' := B'.cylinder.toMetricBundle)
        (a := Prod.map id K'.point) (hB'.agreesAt_cylinder hF h1) ((hKB' p.2).2.prodMap p.1)⟩

/-- A change of the time keeps the bundle where it is that of a cylinder. -/
private theorem agreesAt_time {P : Type} [TopologicalSpace P] [OrbifoldSpace (𝓡 3) P]
    {S : MetricFrame (𝓡 3) P 3} {B : QuaternionBundle S} {q : P → Y}
    (hq : ContMDiff (𝓡 3) (𝓡 3) ∞ (q ∘ (proj : Cover (𝓡 3) P → P)))
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ u)
    (hu' : ∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1) {x : ℝ × P}
    (h : B.cylinder.AgreesAt F.toMetricBundle (Prod.map id q) x)
    (h' : B.cylinder.AgreesAt F.toMetricBundle (Prod.map id q) (u (x.1, q x.2), x.2)) :
    F.AgreesAt F.toMetricBundle (fun p => (u p, p.2) : ConeManifold E → ConeManifold E)
      (Prod.map id q x) := by
  obtain ⟨j, hjs, hj, hjB⟩ := B.toMetricBundle.exists_agreesAlong_time
    (u := fun p : ℝ × P => u (p.1, q p.2))
    (hu.comp (contMDiff_fst.prodMk (hq.comp contMDiff_snd))) fun p => hu' (p.1, q p.2)
  have h1 : B.cylinder.AgreesAt B.cylinder.toMetricBundle j x := hjB.agreesAt (hjs.ge trivial)
  exact h.of_comp_eq (MetricBundle.AgreesAt.comp (X := ConeManifold E) (f := Prod.map id q)
    ((hj x).symm ▸ h') h1) (.of_forall fun z => (congrArg (Prod.map id q) (hj z)).symm)

/-- **Changes of the time** keep the bundle if the surface stands still where something moves. -/
private theorem exists_agreesAlong (hF : G.IsTotal F) (hK : ∀ p, p.1 ≤ a → IsStillAt F K p)
    (hK' : ∀ p, b ≤ p.1 → IsStillAt F K' p) (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ u)
    (hu' : ∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1)
    (h : ∀ p, (∀ᶠ q in 𝓝 p, u q = q.1) ∨ p.2 ∈ G.region ∨ (p.1 ≤ a ∧ u p ≤ a) ∨
      b ≤ p.1 ∧ b ≤ u p) :
    ∃ Ψ : OpenPartialHomeomorph (ConeManifold E) (ConeManifold E), Ψ.source = univ ∧
      (∀ p, Ψ p = (u p, p.2)) ∧ F.AgreesAlong F.toMetricBundle Ψ := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨.refl _, rfl, fun p => isEmptyElim p.2, .refl F.toMetricBundle⟩
  have hm (y : Y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => hu' (t, y)
  have hs (K : G.LinkSlice FloerSlice) : ContMDiff (𝓡 3) (𝓡 3) ∞ (K.point ∘ proj) :=
    ConeStructure.contMDiff_comp_proj (K.ground isOpen_univ (subset_univ _)).isLocalDiffeomorphAt
  have hlink (K : G.LinkSlice FloerSlice) {p : ℝ × Y}
      (h1 : IsStillAt F K (p.1, K.point.symm p.2)) (h2 : IsStillAt F K (u p, K.point.symm p.2)) :
      F.AgreesAt F.toMetricBundle (fun p => (u p, p.2) : ConeManifold E → ConeManifold E) p := by
    have h0 : K.point (K.point.symm p.2) = p.2 := K.point.apply_symm_apply _
    have h3 := agreesAt_time (hs K) hu hu' h1.2 (by rw [h0]; exact h2.2)
    rwa [show Prod.map id K.point (p.1, K.point.symm p.2) = p from Prod.ext rfl h0] at h3
  refine ⟨(InstantonKnot.Join.isOpenEmbedding_time hu.continuous hm).toOpenPartialHomeomorph _, rfl,
    fun _ => rfl, .of_forall fun p _ => ?_⟩
  rcases h p with h1 | h1 | h1 | h1
  · exact ((MetricBundle.AgreesAlong.refl F.toMetricBundle).agreesAt (mem_univ p)).congr
      (h1.mono fun q hq => Prod.ext hq rfl)
  · have h0 : G.point (G.point.symm p.2) = p.2 := G.point.apply_symm_apply _
    have h2 (t : ℝ) : G.bundle.cylinder.AgreesAt F.toMetricBundle (Prod.map id G.point)
        (t, G.point.symm p.2) := hF.agreesAlong_still.agreesAt
      ⟨mem_univ _, mem_univ _, (congrArg (· ∈ G.region) h0).mpr h1⟩
    have h3 := agreesAt_time (ConeStructure.contMDiff_comp_proj G.isLocalDiffeomorphAt) hu hu'
      (h2 p.1) (h2 _)
    rwa [show Prod.map id G.point (p.1, G.point.symm p.2) = p from Prod.ext rfl h0] at h3
  · exact hlink K (hK _ h1.1) (hK _ h1.2)
  · exact hlink K' (hK' _ h1.1) (hK' _ h1.2)

/-- **Changes of the time** of a surface between two times. -/
private theorem exists_isEmbedded_time (hF : G.IsTotal F) (hK : ∀ p, p.1 ≤ a → IsStillAt F K p)
    (hK' : ∀ p, b ≤ p.1 → IsStillAt F K' p) (hu : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ u)
    (hu' : ∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1)
    (h : ∀ p, (∀ᶠ q in 𝓝 p, u q = q.1) ∨ p.2 ∈ G.region ∨ (p.1 ≤ a ∧ u p ≤ a) ∨
      b ≤ p.1 ∧ b ≤ u p) {s t s' t' : ℝ} (hst : s < t)
    (h₁ : ∀ r y, r ≤ s + 1 / 2 → u (r, y) = s' + (r - s))
    (h₂ : ∀ r y, t - 1 / 2 ≤ r → u (r, y) = t' + (r - t))
    {X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice} {i}
    (hX : X.IsEmbedded F (Ioo s t ×ˢ univ : Set (ℝ × Y))
      (fun _ => earlyEnd (K.neck E s one_half_pos))
      (fun _ => lateEnd (K'.neck E t one_half_pos)) i) :
    ∃ j, (∀ x, j x = (u (i x), (i x).2)) ∧ X.IsEmbedded F (Ioo s' t' ×ˢ univ : Set (ℝ × Y))
      (fun _ => earlyEnd (K.neck E s' one_half_pos))
      (fun _ => lateEnd (K'.neck E t' one_half_pos)) j := by
  obtain ⟨Ψ, hΨs, hΨ, hΨF⟩ := exists_agreesAlong hF hK hK' hu hu' h
  have hm (y : Y) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => hu' (t, y)
  have h3 (y : Y) : u (s, y) = s' := by rw [h₁ _ _ (by linarith), sub_self, add_zero]
  have h4 (y : Y) : u (t, y) = t' := by rw [h₂ _ _ (by linarith), sub_self, add_zero]
  have hinv {s : ℝ} (hs : 1 < s) : 0 < s⁻¹ ∧ s⁻¹ < 1 :=
    ⟨inv_pos.2 (one_pos.trans hs), inv_lt_one_of_one_lt₀ hs⟩
  have h5 := hX.trans hΨF (hΨs ▸ subset_univ _)
    (e₁ := fun _ => earlyEnd (K.neck E s' one_half_pos))
    (e₁' := fun _ => lateEnd (K'.neck E t' one_half_pos)) (fun _ p hp => by
      have h5 := hinv (show 1 < 1 - p.1 by linarith)
      refine (hΨ _).trans (Prod.ext ((h₁ (s + 1 / 2 * (1 - p.1)⁻¹) _ (by linarith)).trans ?_) rfl)
      exact congrArg (s' + ·) (add_sub_cancel_left _ _)) (fun _ p hp => by
      have h5 := hinv (show 1 < 1 + p.1 by linarith)
      refine (hΨ _).trans (Prod.ext
        ((h₂ (t + 1 / 2 * -(1 + p.1)⁻¹) _ (by linarith)).trans ?_) rfl)
      exact congrArg (t' + ·) (add_sub_cancel_left _ _))
  refine ⟨_, fun x => hΨ _, (congrArg (fun U => X.IsEmbedded F U _ _ _) ?_).mp h5⟩
  ext ⟨r, y⟩
  constructor
  · rintro ⟨p, hp, h⟩
    rw [hΨ] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨h3 p.2 ▸ hm p.2 hp.1.1, h4 p.2 ▸ hm p.2 hp.1.2⟩, trivial⟩
  · rintro ⟨h, -⟩
    rw [← h3 y, ← h4 y] at h
    obtain ⟨r, hr, rfl⟩ := intermediate_value_Ioo hst.le
      (hu.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn h
    exact ⟨(r, y), ⟨hr, trivial⟩, hΨ _⟩

/-- **Longer slabs** are the same bordism. -/
private theorem exists_isEmbedded (hab : a < b) (hF : G.IsTotal F)
    (hK : ∀ p, p.1 ≤ a → IsStillAt F K p) (hK' : ∀ p, b ≤ p.1 → IsStillAt F K' p)
    {X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice} {i}
    (hX : X.IsEmbedded F (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y))
      (fun _ => earlyEnd (K.neck E (a - 1) one_half_pos))
      (fun _ => lateEnd (K'.neck E (b + 1) one_half_pos)) i) {t t' : ℝ} (ht : t ≤ a - 1)
    (ht' : b + 1 ≤ t') :
    ∃ j, X.IsEmbedded F (Ioo t t' ×ˢ univ : Set (ℝ × Y))
      (fun _ => earlyEnd (K.neck E t one_half_pos)) (fun _ => lateEnd (K'.neck E t' one_half_pos))
        j := by
  have h1 (s r : ℝ) : ContDiff ℝ ∞ fun t : ℝ => r + (t - s) := by fun_prop
  have h2 (s r t : ℝ) : 0 < deriv (fun t : ℝ => r + (t - s)) t := by
    rw [deriv_const_add, deriv_sub_const_fun, deriv_id'']
    exact one_pos
  obtain ⟨f, hf, hf', hfa, hfb⟩ := RibbonGraphB.exists_smooth_increasing_glue (h1 (a - 1) t)
    contDiff_id (h2 (a - 1) t) (fun t => by simp) (show a - 1 / 2 < a - 1 / 4 by linarith)
    (show t + (a - 1 / 2 - (a - 1)) < a - 1 / 4 by linarith)
  obtain ⟨θ, hθ, hθ', h3, h4⟩ := RibbonGraphB.exists_smooth_increasing_glue hf (h1 (b + 1) t') hf'
    (h2 (b + 1) t') (show b + 1 / 4 < b + 1 / 2 by linarith) (by
      rw [hfb _ (by linarith), id]
      linarith)
  have hm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have h5 {r : ℝ} (hr : a - 1 / 4 ≤ r) (hr' : r ≤ b + 1 / 4) : θ r = r :=
    (h3 r hr').trans (hfb r hr)
  have h6 := h5 (r := a - 1 / 4) le_rfl (by linarith)
  have h7 := h5 (r := b + 1 / 4) (by linarith) le_rfl
  obtain ⟨j, -, hj⟩ := exists_isEmbedded_time hF hK hK' (u := fun p => θ p.1)
    (hθ.contMDiff.comp contMDiff_fst) (fun p => hθ' p.1) (fun p => by
      rcases le_or_gt p.1 (a - 1 / 4) with h | h
      · exact .inr (.inr (.inl ⟨by linarith, by linarith [hm.monotone h]⟩))
      rcases le_or_gt (b + 1 / 4) p.1 with h' | h'
      · exact .inr (.inr (.inr ⟨by linarith, by linarith [hm.monotone h']⟩))
      · exact .inl ((continuous_fst.continuousAt.eventually (Ioo_mem_nhds h h')).mono
          fun q hq => h5 hq.1.le hq.2.le)) (by linarith)
    (fun r _ hr => (h3 r (by linarith)).trans (hfa r (by linarith)))
    (fun r _ hr => h4 r (by linarith)) hX
  exact ⟨j, hj⟩

/-- A change of the time which moves the times near `σ` to those near `σ'`, over a compact set. -/
private theorem exists_push {A O : Set Y} (hA : IsClosed A) (hO : IsOpen O) (hAO : A ⊆ O)
    {β τ σ σ' : ℝ} (hβ : 0 ≤ β) (hτ : β + 1 ≤ τ) (hσ : σ ≤ σ') :
    ∃ u : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ p : ℝ × Y, 0 < deriv (fun t => u (t, p.2)) p.1) ∧
      (∀ p, (∀ᶠ q in 𝓝 p, u q = q.1) ∨ p.2 ∈ O) ∧ (∀ r y, r ≤ σ - τ + 1 / 2 → u (r, y) = r) ∧
      (∀ r y, σ' + τ - 1 / 2 ≤ r → u (r, y) = r) ∧
      ∀ r, |r - σ| ≤ β → ∀ y ∈ A, u (r, y) = r + (σ' - σ) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => t + (σ' - σ) := by fun_prop
  have h2 (t : ℝ) : 0 < deriv (fun t : ℝ => t + (σ' - σ)) t := by simp
  obtain ⟨f, hf, hf', hf₁, hf₂⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id h1
    (fun t => by simp) h2 (show σ - τ + 1 / 2 < σ - β by linarith) (by
      rw [id]
      linarith)
  obtain ⟨v, hv, hv', hv₁, hv₂⟩ := RibbonGraphB.exists_smooth_increasing_glue hf contDiff_id hf'
    (fun t => by simp) (show σ + β < σ' + τ - 1 / 2 by linarith) (by
      rw [hf₂ _ (by linarith), id]
      linarith)
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl hA (disjoint_compl_left_iff_subset.2 hAO)
  have hχs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.2 :=
    χ.contMDiff.comp contMDiff_snd
  have hs (r : ℝ) (y : Y) (h : v r = r) : (1 - χ y) * r + χ y * v r = r := by
    rw [h]
    ring
  refine ⟨fun p => (1 - χ p.2) * p.1 + χ p.2 * v p.1,
    ((contMDiff_const.sub hχs).mul contMDiff_fst).add (hχs.mul (hv.contMDiff.comp contMDiff_fst)),
    fun p => ?_, fun p => ?_, fun r y hr => hs r y ((hv₁ r (by linarith)).trans (hf₁ r hr)),
    fun r y hr => hs r y (hv₂ r hr), fun r hr y hy => ?_⟩
  · have h3 := (((hasDerivAt_id p.1).const_mul (1 - χ p.2)).add
      ((hv.differentiable (by simp) p.1).hasDerivAt.const_mul (χ p.2))).deriv
    refine lt_of_lt_of_eq ?_ h3.symm
    rcases (hχ p.2).1.eq_or_lt with h4 | h4
    · rw [← h4]
      norm_num
    · nlinarith [hv' p.1, mul_pos h4 (hv' p.1), (hχ p.2).2]
  · by_cases hp : p.2 ∈ O
    · exact .inr hp
    · refine .inl ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (eventually_nhdsSet_iff_forall.1 hχ0 _ hp)] with q hq
      rw [hq]
      ring
  · have h3 := abs_le.1 hr
    show (1 - χ y) * r + χ y * v r = _
    rw [hχ1.self_of_nhdsSet y hy, hv₁ r (by linarith), hf₂ r (by linarith)]
    ring

private theorem isTiltedNeck {s : ℝ}
    (hK : ∀ p : ℝ × K.slice.Space, |p.1 - s| < 1 / 2 → IsStillAt F K p) :
    F.IsTiltedNeck K.slice.datum.bundle (K.neck E s one_half_pos) :=
  QuaternionBundle.isTiltedNeck_of_agreesAt (h := .const Y s) contMDiff_const one_half_pos
    (K.isGraphNeck_neck E s one_half_pos) hK

/-- **The neck at a time** where the surface stands still. -/
private theorem isLevelNeck {s : ℝ}
    (hK : ∀ p : ℝ × K.slice.Space, |p.1 - s| < 1 / 2 → IsStillAt F K p) :
    IsLevelNeck F K.slice (K.neck E s one_half_pos) (fun _ => .refl ℝ ℍ[ℝ])
      fun x : ℝ × Y => 2 * (x.1 - s) := by
  have h1 := isTiltedNeck hK
  have h2 := h1.agreesAlong
  refine ⟨⟨h2.isPositive, fun _ _ _ => rfl, h2.isCovered⟩, h1.source_eq,
    continuous_const.mul (continuous_fst.sub continuous_const), fun t y _ => ?_, fun x hx => ?_⟩
  · show 2 * (s + 1 / 2 * t - s) = t
    ring
  · have h3 : K.neck E s one_half_pos (2 * (x.1 - s), K.point.symm x.2) = x :=
      Prod.ext (show s + 1 / 2 * (2 * (x.1 - s)) = x.1 by ring) (K.point.apply_symm_apply _)
    exact h3 ▸ (K.neck E s one_half_pos).map_source (h1.source_eq.ge ⟨hx, trivial⟩)

section

variable {J : FloerSlice} {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K.slice.Space → ℝ} {β δ σ τ : ℝ}

/-- The cylinder over a link lies in the surface where this stands still. -/
private theorem exists_still (hK : ∀ p : ℝ × K.slice.Space, |p.1 - σ| < τ → IsStillAt F K p) :
    ∃ φ : OpenPartialHomeomorph (ℝ × K.slice.Space) (ConeManifold E),
      φ.source = {p | |p.1 - σ| < τ} ∧ (∀ p, φ p = (p.1, K.point p.2)) ∧
        K.slice.bundle.cylinder.AgreesAlong F.toMetricBundle φ :=
  ⟨((Homeomorph.refl ℝ).prodCongr K.point).toOpenPartialHomeomorph.restrOpen _
    (isOpen_lt (by fun_prop) continuous_const), univ_inter _, fun _ => rfl,
    .of_forall fun p hp => (hK p hp.2).2⟩

/-- **A neck in the cylinder over a link**, at the time `σ`. -/
private theorem exists_isLevelNeck (h : IsInnerNeck K.slice J c n f β δ)
    (hK : ∀ p : ℝ × K.slice.Space, |p.1 - σ| < β → IsStillAt F K p) :
    ∃ d : OpenPartialHomeomorph (ℝ × J.Space) (ConeManifold E),
      (∀ p, d p = ((c (p.1 / 8, p.2)).1 + σ, K.point (c (p.1 / 8, p.2)).2)) ∧
        IsLevelNeck F J d (fun p => n (p.1 / 8, p.2))
          fun x : ℝ × Y => 8 * f (x.1 - σ, K.point.symm x.2) := by
  obtain ⟨φ, hφs, hφ, hφF⟩ := exists_still hK
  obtain ⟨d, hds, hd, hdm⟩ := h.exists_neck (x₀ := 0) (by simp) (g := fun t => t + σ)
    (by fun_prop) fun t => by simp
  simp only [zero_add] at hd hdm
  have hlt {t : ℝ} (ht : t ∈ Ioo (-1) 1) : t / 8 ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [ht.1, ht.2]
  have h1 : (d.trans φ).source = Ioo (-1) 1 ×ˢ univ := by
    rw [OpenPartialHomeomorph.trans_source, inter_eq_left.2, hds]
    intro p hp
    rw [mem_preimage, hφs, hd]
    show |(c (p.1 / 8, p.2)).1 + σ - σ| < β
    rw [add_sub_cancel_right]
    exact h.abs_fst_neck (hlt (hds.le hp).1) p.2
  have h2 (p) : d.trans φ p = ((c (p.1 / 8, p.2)).1 + σ, K.point (c (p.1 / 8, p.2)).2) :=
    (hφ (d p)).trans (by rw [hd])
  have h3 : Continuous fun x : ℝ × Y => (x.1 - σ, K.point.symm x.2) :=
    (continuous_fst.sub continuous_const).prodMk (K.point.symm.continuous.comp continuous_snd)
  have h4 {x : ℝ × Y} {q : ℝ × J.Space} (hq : c q = (x.1 - σ, K.point.symm x.2)) :
      d.trans φ (8 * q.1, q.2) = x := by
    rw [h2, mul_div_cancel_left₀ _ (by norm_num), Prod.mk.eta, hq]
    exact Prod.ext (sub_add_cancel _ _) (K.point.apply_symm_apply _)
  refine ⟨d.trans φ, h2, hdm.trans hφF.isPositive (fun _ _ _ => rfl) hφF.isCovered, h1,
    continuous_const.mul (h.continuous.comp h3), fun t y ht => ?_, fun x hx => ?_⟩
  · rw [h2]
    show 8 * f ((c (t / 8, y)).1 + σ - σ, K.point.symm (K.point (c (t / 8, y)).2)) = t
    rw [add_sub_cancel_right, K.point.symm_apply_apply, Prod.mk.eta, h.apply_neck _ _ (hlt ht)]
    ring
  · have h5 := h.mem_target (x.1 - σ, K.point.symm x.2)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h6 := h.apply_neck _ (c.symm (x.1 - σ, K.point.symm x.2)).2
      (h.source_eq.le (c.map_target h5)).1
    rw [Prod.mk.eta, c.right_inv h5] at h6
    exact h4 (c.right_inv h5) ▸ (d.trans φ).map_source (h1.ge ⟨h6 ▸ hx, trivial⟩)

/-- **The outside of a neck** between two times. -/
private theorem exists_isPart (h : IsInnerNeck K.slice J c n f β δ)
    {R : Bordism (Sum.elim (fun _ : Unit => K.slice) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => K.slice) noSlice)} (hR : R.IsOuter c n f β) (hτ : β + 1 ≤ τ)
    (hK : ∀ p : ℝ × K.slice.Space, |p.1 - σ| < τ → IsStillAt F K p) :
    ∃ a S, R.IsPart F {x : ℝ × Y | |x.1 - σ| < τ ∧ 0 < f (x.1 - σ, K.point.symm x.2)}
      (Sum.rec (fun _ => earlyEnd (K.neck E (σ - τ) one_half_pos)) fun _ p =>
        ((c ((1 - p.1)⁻¹ / 8, p.2)).1 + σ, K.point (c ((1 - p.1)⁻¹ / 8, p.2)).2))
      (Sum.rec (fun _ => lateEnd (K.neck E (σ + τ) one_half_pos)) fun k => k.elim)
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun _ p => n ((1 - p.1)⁻¹ / 8, p.2))
      (Sum.rec (fun _ _ => .refl ℝ ℍ[ℝ]) fun k => k.elim) a S := by
  have hβ := h.pos_left
  obtain ⟨g, hg, hg', hgr, hg₁, hg₂, hg₃⟩ := exists_slabTime hβ.le (a := 1 - τ) (b := τ - 1)
    (by linarith) (by linarith)
  have hgm := strictMono_of_deriv_pos hg'
  obtain ⟨φ, hφs, hφ, hφF⟩ := exists_still hK
  obtain ⟨a, S, h1⟩ := h.isOutside hR (x₀ := 0) (by simp) (g := fun t => g t + σ)
    (hg.add contDiff_const) fun t => (hg' t).trans_eq (deriv_add_const _).symm
  simp only [zero_add] at h1
  have hr (t : ℝ) : |g t + σ - σ| < τ := by
    have h2 := hgr.le ⟨t, rfl⟩
    rw [add_sub_cancel_right, abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  have h2 := h1.trans hφF.isPositive (fun _ _ _ => rfl) hφF.isCovered
    (image_subset_iff.2 fun x _ => hφs.ge (hr x.1))
  have h3 (t : ℝ) (z : K.slice.Space) : 0 < f (g t + σ - σ, z) ↔ 0 < f (t, z) :=
    h.lt_apply_iff (g := fun t => g t + σ) (hgm.add_const σ)
      (fun t ht => congrArg (· + σ) (hg₂ t ht)) one_pos t z
  have h4 : φ '' ((fun x => (g x.1 + σ, x.2)) '' {x | 0 < f x}) =
      {x : ℝ × Y | |x.1 - σ| < τ ∧ 0 < f (x.1 - σ, K.point.symm x.2)} := by
    ext ⟨r, y⟩
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, h4⟩
      rw [hφ] at h4
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      refine ⟨hr x.1, ?_⟩
      show 0 < f (g x.1 + σ - σ, K.point.symm (K.point x.2))
      rw [K.point.symm_apply_apply]
      exact (h3 _ _).2 hx
    · rintro ⟨h4, h5⟩
      have h6 := abs_lt.1 h4
      obtain ⟨t, ht⟩ := hgr.ge ⟨show 1 - τ - 1 < r - σ by linarith [h6.1],
        show r - σ < τ - 1 + 1 by linarith [h6.2]⟩
      obtain rfl : r = g t + σ := by
        rw [ht, sub_add_cancel]
      exact ⟨_, ⟨(t, K.point.symm y), (h3 _ _).1 h5, rfl⟩,
        (hφ _).trans (Prod.ext rfl (K.point.apply_symm_apply _))⟩
  refine ⟨_, _, (h4 ▸ h2).of_eqOn (Sum.rec (fun _ p hp => ?_) fun _ p hp => ?_)
    (Sum.rec (fun _ p hp => ?_) fun k => k.elim)
    (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
    (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)⟩
  · refine (hφ _).trans (Prod.ext ?_ rfl)
    show g (p.1 - β) + σ = σ - τ + 1 / 2 * (1 - p.1)⁻¹
    rw [hg₁ _ (by linarith), sub_add_cancel]
    ring
  · have h5 := inv_pos.2 (show 0 < 1 - p.1 by linarith)
    have h6 := inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)
    exact (hφ _).trans (Prod.ext (congrArg (· + σ) (hg₂ _ (h.abs_fst_neck
      ⟨by linarith, by linarith⟩ p.2).le)) rfl)
  · refine (hφ _).trans (Prod.ext ?_ rfl)
    show g (p.1 + β) + σ = σ + τ + 1 / 2 * -(1 + p.1)⁻¹
    rw [hg₃ _ (by linarith), add_sub_cancel_right]
    ring

end

section

variable {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {k : OpenPartialHomeomorph X.Space (ConeManifold E)}

/-- **Necks in an embedded bordism.** -/
private theorem isLevelNeck_comap (hks : k.source = univ)
    (hk : X.bundle.AgreesAlong F.toMetricBundle k) {L : FloerSlice}
    {c : OpenPartialHomeomorph (ℝ × L.Space) (ConeManifold E)} {m φ} (h : IsLevelNeck F L c m φ)
    (hc : c.target ⊆ k.target) : IsLevelNeck X.bundle L (c.trans k.symm) m fun x => φ (k x) := by
  have hs : (c.trans k.symm).source = c.source :=
    inter_eq_left.2 fun p hp => hc (c.map_source hp)
  refine ⟨h.toIsMark.trans hk.symm.isPositive (fun _ _ _ => rfl) hk.symm.isCovered,
    hs.trans h.source_eq, h.continuous.comp (continuousOn_univ.1 (hks ▸ k.continuousOn)),
    fun t y ht => ?_, fun x hx => ⟨hks.ge trivial, h.mem_target _ hx⟩⟩
  show φ (k (k.symm (c (t, y)))) = t
  rw [k.right_inv (hc (c.map_source (h.source_eq.ge ⟨ht, trivial⟩)))]
  exact h.apply_neck t y ht

/-- **Parts of an embedded bordism.** -/
private theorem exists_isPart_comap {ι κ : Type} {P : ι → FloerSlice} {P' : κ → FloerSlice}
    {Z : Bordism P P'} {U e e' m m' a S} (h : Z.IsPart F U e e' m m' a S) (hks : k.source = univ)
    (hk : X.bundle.AgreesAlong F.toMetricBundle k) (hU : U ⊆ k.target) :
    ∃ a S, Z.IsPart X.bundle (k ⁻¹' U) (fun i p => k.symm (e i p)) (fun i p => k.symm (e' i p)) m m'
      a S := by
  have h1 := h.trans hk.symm.isPositive (fun _ _ _ => rfl) hk.symm.isCovered hU
  have h2 : k.symm '' U = k ⁻¹' U := by
    rw [k.symm_image_eq_source_inter_preimage hU, hks, univ_inter]
  exact ⟨_, _, h2 ▸ h1⟩

end

/-- The time on the copies of a neck does not depend on the link. -/
private theorem copyLevel_eq (K₀ K K' : G.LinkSlice FloerSlice) (f : ℝ × K₀.slice.Space → ℝ) (t : ℝ)
    (y : Y) : copyLevel (K₀.toSlice K) f (t, K.point.symm y) =
      copyLevel (K₀.toSlice K') f (t, K'.point.symm y) := by
  by_cases hy : y ∈ G.region
  · have h1 (K : G.LinkSlice FloerSlice) : copyLevel (K₀.toSlice K) f (t, K.point.symm y) =
        min (f (t, K₀.point.symm y)) 1 := by
      have h2 := copyLevel_apply (κ := K₀.toSlice K) (f := f) (z := K₀.point.symm y)
        ⟨trivial, (congrArg (· ∈ G.region) (K₀.point.apply_symm_apply y)).mpr hy⟩ t
      rwa [show K₀.toSlice K (K₀.point.symm y) = K.point.symm y from
        congrArg K.point.symm (K₀.point.apply_symm_apply y)] at h2
    rw [h1, h1]
  · have h1 (K : G.LinkSlice FloerSlice) : copyLevel (K₀.toSlice K) f (t, K.point.symm y) = 1 :=
      if_neg fun h => hy (by
        have h2 : K₀.point ((K₀.toSlice K).symm (K.point.symm y)) ∈ G.region :=
          ((K₀.toSlice K).map_target h).2
        have h3 : K.point.symm (K₀.point ((K₀.toSlice K).symm (K.point.symm y))) = K.point.symm y :=
          (K₀.toSlice K).right_inv h
        rwa [K.point.symm.injective h3] at h2)
    rw [h1, h1]

variable {K₀ : G.LinkSlice FloerSlice} {J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × K₀.slice.Space)}
  {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × K₀.slice.Space → ℝ} {β δ : ℝ}
  {A : Set K₀.slice.Space}

/-- The inside of a copy of a neck. -/
private theorem mem_image_of_copyLevel_lt (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) {t : ℝ} {y : Y}
    (h : copyLevel (K₀.toSlice K) f (t, K.point.symm y) < 1) : y ∈ K₀.point '' A := by
  obtain ⟨z, -, h1, h2⟩ := exists_of_copyLevel_lt h
  exact ⟨z, by_contra fun h3 => (hf t z h3).not_gt (h2 ▸ h), K.point.symm.injective h1⟩

/-- **The maps of a neck commute with the maps of surfaces** which stand still near the neck, up to
one sign. -/
theorem IsMap.exists_apply_outside [ConnectedSpace Y] (h : IsInnerNeck K₀.slice J c n f β δ)
    (hJ : J.IsEven) (hA : IsCompact A) (hAG : A ⊆ K₀.point ⁻¹' G.region)
    (hf : ∀ t, ∀ z ∉ A, 1 ≤ f (t, z)) {b b'} (hb : K₀.IsOuterCount K c n f β b)
    (hb' : K₀.IsOuterCount K' c n f β b') {D : Set (ℝ × Y)} {s t : ℝ}
    {m : K.slice.homology →+ K'.slice.homology} (hm : K.IsMap K' D s t m) :
    ∃ e : ℤˣ, ∀ θ x, m (FloerSlice.homologyMap (outsideMatrix b θ) x) =
      e • FloerSlice.homologyMap (outsideMatrix b' θ) (m x) := by
  obtain ⟨R, r, r', hR, hb⟩ := hb
  obtain ⟨R', q, q', hR', hb'⟩ := hb'
  obtain ⟨X, ⟨hst, E, hE, -, -, hX⟩, hm⟩ := hm
  obtain ⟨T, F, hF, hK, hK'⟩ := exists_isTotal_isStillAt hst hE
  have h₁ := h.copy hA (K₀.isCopy K hAG) hf
  have h₂ := h.copy hA (K₀.isCopy K' hAG) hf
  have hβ := h.pos_left
  obtain ⟨X₀, i, hi, i', V', hi'⟩ := hX.exists_isEmbedded_of_isTotal dvd_rfl
    ((nonempty_Ioo.2 (by linarith)).prod univ_nonempty) hF
    (fun _ => isTiltedNeck fun p hp => hK p (by linarith [(abs_lt.1 hp).2]))
    fun _ => isTiltedNeck fun p hp => hK' p (by linarith [(abs_lt.1 hp).1])
  have hm₀ := hi'.isMap_iff.1 hm
  -- two times at which the neck lies in the surface
  obtain ⟨τ, hτ⟩ : ∃ τ, β + 2 ≤ τ := ⟨_, le_rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ + τ ≤ s - 1 := ⟨s - 1 - τ, (sub_add_cancel _ _).le⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ', t + 1 ≤ σ' - τ := ⟨t + 1 + τ, (add_sub_cancel_right _ _).ge⟩
  obtain ⟨j, hj⟩ := exists_isEmbedded hst hF hK hK' hi (t := σ - τ) (t' := σ' + τ) (by linarith)
    (by linarith)
  obtain ⟨j₁, hj₁⟩ := exists_isEmbedded hst hF hK hK' hi (t := σ + τ) (t' := σ' + τ) hσ
    (by linarith)
  obtain ⟨j₂, hj₂⟩ := exists_isEmbedded hst hF hK hK' hi (t := σ - τ) (t' := σ' - τ) (by linarith)
    hσ'
  obtain ⟨u, hu, hu', hu₀, hu₁, hu₂, hu₃⟩ := exists_push (hA.image K₀.point.continuous).isClosed
    G.isOpen_region (image_subset_iff.2 hAG) (σ := σ) (σ' := σ') hβ.le (show β + 1 ≤ τ by linarith)
    (by linarith)
  obtain ⟨k, hkj, hk⟩ := exists_isEmbedded_time hF hK hK' hu hu' (fun p => (hu₀ p).imp_right .inl)
    (s' := σ - τ) (t' := σ' + τ) (by linarith) (fun r y hr => (hu₁ r y hr).trans (by ring))
    (fun r y hr => (hu₂ r y hr).trans (by ring)) hj
  have hs {i : OpenPartialHomeomorph X₀.Space (ConeManifold E)} (hi : i.source = univ) {x z}
      (h : i x = z) : i.symm z = x := h ▸ i.left_inv (hi.ge trivial)
  have hjx (x : X₀.Space) := (hj.target_eq.le (j.map_source (hj.source_eq.ge (mem_univ x)))).1
  have hkx (x : X₀.Space) := (hk.target_eq.le (k.map_source (hk.source_eq.ge (mem_univ x)))).1
  have hpush {x : X₀.Space}
      (h : copyLevel (K₀.toSlice K) f ((j x).1 - σ, K.point.symm (j x).2) < 1) :
      |(j x).1 - σ| < β ∧ (k x).1 = (j x).1 + (σ' - σ) := by
    have h3 := h₁.abs_fst_lt _ h
    exact ⟨h3, (congrArg Prod.fst (hkj x)).trans (hu₃ _ h3.le _ (mem_image_of_copyLevel_lt hf h))⟩
  -- the neck in the surface
  obtain ⟨d, hd, hdJ⟩ := exists_isLevelNeck (F := F) h₁ (σ := σ) fun p hp =>
    hK p (by linarith [(abs_lt.1 hp).2])
  have hcK := isLevelNeck (F := F) (K := K) (s := σ + τ) fun p hp =>
    hK p (by linarith [(abs_lt.1 hp).2])
  have hcK' := isLevelNeck (F := F) (K := K') (s := σ' - τ) fun p hp =>
    hK' p (by linarith [(abs_lt.1 hp).1])
  -- the outsides of the neck
  obtain ⟨_, _, h3⟩ := exists_isPart (F := F) h₁ hR (σ := σ) (show β + 1 ≤ τ by linarith)
    fun p hp => hK p (by linarith [(abs_lt.1 hp).2])
  obtain ⟨_, _, h3⟩ := exists_isPart_comap h3 hj.source_eq hj.agreesAlong fun x hx =>
    hj.target_eq.ge ⟨⟨by linarith [(abs_lt.1 hx.1).1], by linarith [(abs_lt.1 hx.1).2]⟩, trivial⟩
  obtain ⟨_, _, h4⟩ := exists_isPart (F := F) h₂ hR' (σ := σ') (show β + 1 ≤ τ by linarith)
    fun p hp => hK' p (by linarith [(abs_lt.1 hp).1])
  obtain ⟨_, _, h4⟩ := exists_isPart_comap h4 hk.source_eq hk.agreesAlong fun x hx =>
    hk.target_eq.ge ⟨⟨by linarith [(abs_lt.1 hx.1).1], by linarith [(abs_lt.1 hx.1).2]⟩, trivial⟩
  -- the rest of the surface
  obtain ⟨_, _, h5⟩ := exists_isPart_comap hj₁.isPart_refl hj.source_eq hj.agreesAlong fun x hx =>
    hj.target_eq.ge ⟨⟨by linarith [hx.1.1], hx.1.2⟩, trivial⟩
  obtain ⟨_, _, h6⟩ := exists_isPart_comap hj₂.isPart_refl hk.source_eq hk.agreesAlong fun x hx =>
    hk.target_eq.ge ⟨⟨hx.1.1, by linarith [hx.1.2]⟩, trivial⟩
  have h7 : j ⁻¹' {x : ℝ × Y | |x.1 - σ| < τ ∧
      0 < copyLevel (K₀.toSlice K) f (x.1 - σ, K.point.symm x.2)} =
      {x | 0 < 8 * copyLevel (K₀.toSlice K) f ((j x).1 - σ, K.point.symm (j x).2)} ∩
        {x | 2 * ((j x).1 - (σ + τ)) < 0} := by
    ext x
    have h7 := hjx x
    refine ⟨fun ⟨h8, h9⟩ => ⟨mul_pos (by norm_num) h9, ?_⟩, fun ⟨h8, h9⟩ => ⟨?_, ?_⟩⟩
    · show 2 * ((j x).1 - (σ + τ)) < 0
      linarith [(abs_lt.1 h8).2]
    · replace h9 : 2 * ((j x).1 - (σ + τ)) < 0 := h9
      exact abs_lt.2 ⟨by linarith [h7.1], by linarith⟩
    · exact pos_of_mul_pos_right h8 (by norm_num)
  have h8 : k ⁻¹' {x : ℝ × Y | |x.1 - σ'| < τ ∧
      0 < copyLevel (K₀.toSlice K') f (x.1 - σ', K'.point.symm x.2)} =
      {x | 0 < 8 * copyLevel (K₀.toSlice K) f ((j x).1 - σ, K.point.symm (j x).2)} ∩
        {x | 0 < 2 * ((k x).1 - (σ' - τ))} := by
    ext x
    have h8 := hkx x
    have h9 : 0 < copyLevel (K₀.toSlice K') f ((k x).1 - σ', K'.point.symm (k x).2) ↔
        0 < copyLevel (K₀.toSlice K) f ((j x).1 - σ, K.point.symm (j x).2) := by
      rw [copyLevel_eq K₀ K' K, hkj]
      by_cases hy : (j x).2 ∈ K₀.point '' A
      · have hm : StrictMono fun t => u (t, (j x).2) :=
          strictMono_of_deriv_pos fun t => hu' (t, (j x).2)
        have h9 := h₁.lt_apply_iff (g := fun t => u (t + σ, (j x).2))
          (hm.comp (strictMono_id.add_const σ)) (τ := σ') (fun t ht => (hu₃ (t + σ)
          (by rwa [add_sub_cancel_right]) _ hy).trans (by ring)) one_pos ((j x).1 - σ)
            (K.point.symm (j x).2)
        rwa [sub_add_cancel] at h9
      · exact iff_of_true (one_pos.trans_le (not_lt.1 fun h => hy (mem_image_of_copyLevel_lt hf h)))
          (one_pos.trans_le (not_lt.1 fun h => hy (mem_image_of_copyLevel_lt hf h)))
    refine ⟨fun ⟨h10, h11⟩ => ⟨mul_pos (by norm_num) (h9.1 h11), ?_⟩, fun ⟨h10, h11⟩ => ⟨?_, ?_⟩⟩
    · show 0 < 2 * ((k x).1 - (σ' - τ))
      linarith [(abs_lt.1 h10).1]
    · replace h11 : 0 < 2 * ((k x).1 - (σ' - τ)) := h11
      exact abs_lt.2 ⟨by linarith, by linarith [h8.2]⟩
    · exact h9.2 (pos_of_mul_pos_right h10 (by norm_num))
  have h9 : j ⁻¹' (Ioo (σ + τ) (σ' + τ) ×ˢ univ) = {x | 0 < 2 * ((j x).1 - (σ + τ))} := by
    ext x
    have h7 := hjx x
    refine ⟨fun h => ?_, fun h => ⟨⟨?_, h7.2⟩, trivial⟩⟩
    · show 0 < 2 * ((j x).1 - (σ + τ))
      linarith [h.1.1]
    · replace h : 0 < 2 * ((j x).1 - (σ + τ)) := h
      linarith
  have h10 : k ⁻¹' (Ioo (σ - τ) (σ' - τ) ×ˢ univ) = {x | 2 * ((k x).1 - (σ' - τ)) < 0} := by
    ext x
    have h7 := hkx x
    refine ⟨fun h => ?_, fun h => ⟨⟨h7.1, ?_⟩, trivial⟩⟩
    · show 2 * ((k x).1 - (σ' - τ)) < 0
      linarith [h.1.2]
    · replace h : 2 * ((k x).1 - (σ' - τ)) < 0 := h
      linarith
  have hdj : d.target ⊆ j.target := fun x hx => by
    have h11 := abs_lt.1 (h₁.abs_fst_lt (x.1 - σ, K.point.symm x.2)
      (by linarith [(hdJ.mem_Ioo hx).2]))
    exact hj.target_eq.ge ⟨⟨by linarith [h11.1], by linarith [h11.2]⟩, trivial⟩
  refine exists_apply_outsideMatrix hJ (isLevelNeck_comap hj.source_eq hj.agreesAlong hdJ hdj)
    (isLevelNeck_comap hj.source_eq hj.agreesAlong hcK fun x hx => hj.target_eq.ge ⟨?_, trivial⟩)
    (isLevelNeck_comap hk.source_eq hk.agreesAlong hcK' fun x hx => hk.target_eq.ge ⟨?_, trivial⟩)
    (fun x hx => ?_) (fun p hp => ?_) (fun p hp => ?_)
    ((h7 ▸ h3).of_eqOn (Sum.rec (fun _ p hp => ?_) fun _ p hp => ?_)
      (Sum.rec (fun _ p hp => ?_) fun k => k.elim)
      (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim))
    ((h9 ▸ h5).of_eqOn (fun _ p hp => ?_) (fun _ p hp => ?_) (fun _ _ _ _ => rfl)
      fun _ _ _ _ => rfl)
    ((h10 ▸ h6).of_eqOn (fun _ p hp => ?_) (fun _ p hp => ?_) (fun _ _ _ _ => rfl)
      fun _ _ _ _ => rfl)
    ((h8 ▸ h4).of_eqOn (Sum.rec (fun _ p hp => ?_) fun _ p hp => ?_)
      (Sum.rec (fun _ p hp => ?_) fun k => k.elim)
      (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
      (Sum.rec (fun _ _ _ _ => rfl) fun k => k.elim)) hb hb' hm₀
  · have h11 := hcK.mem_Ioo hx
    exact ⟨by linarith [h11.1], by linarith [h11.2]⟩
  · have h11 := hcK'.mem_Ioo hx
    exact ⟨by linarith [h11.1], by linarith [h11.2]⟩
  · obtain ⟨h11, h12⟩ := hpush (x := x) (by linarith)
    rw [abs_lt] at h11
    exact ⟨by linarith, by linarith⟩
  · have h11 : (j (X₀.incoming () p)).1 = σ - τ + 1 / 2 * (1 - p.1)⁻¹ :=
      congrArg Prod.fst (hj.incoming () p hp)
    have h12 : (k (X₀.incoming () p)).1 = σ - τ + 1 / 2 * (1 - p.1)⁻¹ :=
      congrArg Prod.fst (hk.incoming () p hp)
    have h13 := inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)
    exact ⟨by linarith, by linarith⟩
  · have h11 : (j (X₀.outgoing () p)).1 = σ' + τ + 1 / 2 * -(1 + p.1)⁻¹ :=
      congrArg Prod.fst (hj.outgoing () p hp)
    have h12 : (k (X₀.outgoing () p)).1 = σ' + τ + 1 / 2 * -(1 + p.1)⁻¹ :=
      congrArg Prod.fst (hk.outgoing () p hp)
    have h13 := inv_lt_one_of_one_lt₀ (show 1 < 1 + p.1 by linarith)
    exact ⟨by linarith, by linarith⟩
  · exact hs hj.source_eq (hj.incoming () p (by linarith))
  · exact congrArg j.symm (hd ((1 - p.1)⁻¹, p.2)).symm
  · rfl
  · rfl
  · exact hs hj.source_eq (hj.outgoing () p (by linarith))
  · exact hs hk.source_eq (hk.incoming () p (by linarith))
  · rfl
  · rfl
  · have h11 : (1 - p.1)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
      have h11 := inv_lt_one_of_one_lt₀ (show 1 < 1 - p.1 by linarith)
      have h12 := inv_pos.2 (show 0 < 1 - p.1 by linarith)
      constructor <;> linarith
    have h12 := hdJ.apply_neck _ p.2 h11
    have h13 := j.right_inv (hdj (d.map_source (x := ((1 - p.1)⁻¹, p.2))
      (hdJ.source_eq.ge ⟨h11, trivial⟩)))
    have h14 := (hpush (x := j.symm (d ((1 - p.1)⁻¹, p.2))) (by
      rw [h13]
      linarith [h11.2])).2
    rw [h13] at h14
    refine hs hk.source_eq (x := j.symm (d ((1 - p.1)⁻¹, p.2))) (Prod.ext (h14.trans ?_) ?_)
    · rw [hd]
      exact (add_assoc _ _ _).trans (congrArg (_ + ·) (add_sub_cancel σ σ'))
    · rw [hkj, h13, hd]
      exact (K.point.apply_symm_apply _).trans (K'.point.apply_symm_apply _).symm
  · exact hs hk.source_eq (hk.outgoing () p (by linarith))

end FurtherProofs.Orbifold.Ground.LinkSlice
