/-
A stack of holes without its first hole.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShiftedHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SliceNeck

/-!
# Stacks without their first hole

After its first hole a cylinder with holes is a cylinder with the other holes, whose first label is
multiplied by the map of the first hole.

## Main results

* `FurtherProofs.PropertyP.IsStack.exists_tail`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a a' b b' : N → ℂ}
  {h : ℝ × (N → ℂ)} {L : List (ℝ × (N → ℂ))}

/-- **A stack without its first hole** is the part of the stack after this hole. -/
theorem IsStack.exists_tail (H : IsStack a b (h :: L))
    (hL : (h :: L).Pairwise fun h h' => h.1 < h'.1)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1)
    (ha : IsCircleMap a') (hb : IsCircleMap b')
    (haa' : IsSquareTimes univ (fun y => a y * h.2 y) a') (hbb' : IsSquareTimes univ b b') :
    ∃ (L' : List (ℝ × (N → ℂ))) (H' : IsStack a' b' L')
      (m : (H'.cylinder hf).piece → (H.cylinder hf).piece) (t c : ℝ),
      L'.map Prod.snd = L.map Prod.snd ∧ L'.Pairwise (fun h h' => h.1 < h'.1) ∧ 0 < c ∧
      h.1 ≤ t - c ∧ t + c < 1 ∧ (∀ h ∈ L, t + c ≤ h.1) ∧ Piece.IsPart m ∧
      Piece.CarriesField m (fun x => v ((H'.cylinder hf).base x).2)
        (fun x => v ((H.cylinder hf).base x).2) ∧
      (∀ x, ((H'.cylinder hf).base x).1 < 0 → (H.cylinder hf).base (m x) =
        (t + c * ((H'.cylinder hf).base x).1, ((H'.cylinder hf).base x).2)) ∧
      ∀ y, ((H.cylinder hf).base y).1 ∈ Ioo (t - c) t →
        ∃ x, m x = y ∧ ((H'.cylinder hf).base x).1 < 0 := by
  obtain ⟨hLt, hLp⟩ := List.pairwise_cons.1 hL
  obtain ⟨⟨⟨h0, h1⟩, hh⟩, hLH⟩ := List.forall_mem_cons.1 H.hole
  obtain ⟨u, hhu, hu1, huL⟩ : ∃ t, h.1 < t ∧ t < 1 ∧ ∀ h' ∈ L, t < h'.1 := by
    rcases L with _ | ⟨k, L⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between h1
      exact ⟨t, ht, ht', by simp⟩
    · obtain ⟨t, ht, ht'⟩ := exists_between (hLt k List.mem_cons_self)
      exact ⟨t, ht, ht'.trans (hLH k List.mem_cons_self).1.2, List.forall_mem_cons.2 ⟨ht',
        fun h' hh' => ht'.trans ((List.pairwise_cons.1 hLp).1 h' hh')⟩⟩
  obtain ⟨t, hht, htu⟩ := exists_between hhu
  obtain ⟨c₀, hc₀, hc⟩ := exists_timeChange (L := L) (L' := L) (List.forall₂_same.2 fun _ _ => rfl)
    (u := 0) (v := t) one_pos (htu.trans hu1) hLp hLp (fun h' hh' => ⟨h0.trans_lt (hLt h' hh'),
      (hLH h' hh').1.2⟩) fun h' hh' => ⟨htu.trans (huL h' hh'), (hLH h' hh').1.2⟩
  obtain ⟨c, hc0, hc1⟩ := exists_between (lt_min hc₀ (lt_min (sub_pos.2 hht) (sub_pos.2 htu)))
  obtain ⟨hcc, hct, hcu⟩ : c < c₀ ∧ c < t - h.1 ∧ c < u - t := by
    simpa only [lt_min_iff] using hc1
  obtain ⟨φ, hφ, hφ', hφ0, hφ1, hφL⟩ := hc c hc0 hcc
  have hφm := strictMono_of_deriv_pos hφ'
  have hφh : ∀ {s}, -1 < s → h.1 < φ s := fun {s} hs => by
    have h2 := hφm hs
    rw [hφ0 _ (by norm_num)] at h2
    linarith
  have H' : IsStack a' b' L := ⟨ha, hb, hLH⟩
  let C := H.cylinder hf
  let C' := H'.cylinder hf
  -- the cylinder with the labels of the whole stack
  let F : ℝ × C → ℂ := fun p => h.2 p.2 * stackHole L p
  have hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region :=
    contMDiffOn_complex_mul (hh.contMDiff.comp contMDiff_snd).contMDiffOn
      (contMDiff_stackHole fun h' hh' => (hLH h' hh').2).contMDiffOn
  obtain ⟨m, hm, hmb, -, hmv⟩ := HoledCylinder.exists_isPart_of_timeChange (C := C) hφ hφ'
    C.contMDiffOn_hole hF (fun p hp => ⟨⟨by linarith [hφh hp.1.1], (hφm hp.1.2).trans_le hφ1⟩,
      trivial⟩) (by
        let U : Set (ℝ × N) := {p | p ∈ C.region ∧ F p ≠ 0}
        obtain ⟨r, hr, h2⟩ := (isSquareTimes_earlierHoles (U := U) (L := [h])
          (t := fun p => φ p.1) (y := Prod.snd) (hφ.continuous.comp continuous_fst).continuousOn
            continuous_snd.continuousOn (List.forall_mem_singleton.2
              ⟨hh, fun p hp => hφh hp.1.1.1⟩)).mul (isSquareTimes_timeChange hφ.continuous hφm hφL
                (fun h' hh' => (hLH h' hh').2) (U := U) fun p hp => right_ne_zero_of_mul hp.2)
        refine ⟨r, hr, fun p hp => ⟨(h2 p hp).1, Eq.trans ?_ ((h2 p hp).2.trans ?_)⟩⟩
        · simp [C, cylinder, stackHole]
        · simp [F])
  let C₁ := C.withHole F hF
  let P : Opens (ℝ × N) := C'.part
  let P₁ : Opens (ℝ × N) := C₁.part
  let A : Fin 2 → ℝ × N → ℂ := C'.label
  let A₁ : Fin 2 → ℝ × N → ℂ := C₁.label
  have hA : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A P := C'.isLabelling
  have hA₁ : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A₁ P₁ := C₁.isLabelling
  have hg : MapsTo id (P : Set (ℝ × N)) P₁ := fun p hp => ⟨hp.1, mul_ne_zero
    (norm_ne_zero_iff.1 (hh.norm_eq_one p.2 ▸ one_ne_zero)) hp.2⟩
  obtain ⟨r₀, hr₀, hr₀'⟩ := haa'.symm
  obtain ⟨r₁, hr₁, hr₁'⟩ := hbb'.symm
  let r : Fin 2 → ℝ × N → ℂ := ![fun p => r₀ p.2, fun p => r₁ p.2]
  have hr : ∀ i, ∀ p ∈ P, A₁ i (id p) = r i p ^ 2 * A i p := by
    refine Fin.forall_fin_two.2 ⟨fun p _ => ?_, fun p _ => (hr₁' p.2 trivial).2⟩
    show a p.2 * (h.2 p.2 * stackHole L p) = r₀ p.2 ^ 2 * (a' p.2 * stackHole L p)
    have h2 : a p.2 * h.2 p.2 = r₀ p.2 ^ 2 * a' p.2 := (hr₀' p.2 trivial).2
    linear_combination stackHole L p * h2
  have key := IsLabelling.isPart_and_carriesField_map (hA := hA) (hA' := hA₁)
    (hE := HoledCylinder.finrank_cylinder) (hE' := HoledCylinder.finrank_cylinder)
    (he := isLocalFrameOn_cylinderFrame hf) (he' := isLocalFrameOn_cylinderFrame hf) hg hr
    contMDiffOn_id (Fin.forall_fin_two.2 ⟨hr₀.comp continuous_snd.continuousOn fun _ _ => trivial,
      hr₁.comp continuous_snd.continuousOn fun _ _ => trivial⟩) (injOn_id _) (P := fun _ => 1)
    (fun i j => contMDiffOn_const) (by simp) (fun _ _ => rfl) (fun i p _ => by
      simp [Matrix.one_apply]) (q := fun p => v p.2.2)
    (hv.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn (fun t p _ => hv1 _)
    (s := fun p => v p.2) (s' := fun p => v p.2) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨k, hk, hkp, hkv⟩ : ∃ k : C'.piece → C₁.piece, (∀ x, C₁.base (k x) = C'.base x) ∧
      Piece.IsPart k ∧ Piece.CarriesField k (fun x => v (C'.base x).2) fun x => v (C₁.base x).2 :=
    ⟨_, IsLabelling.base_map (hA := hA) (hA' := hA₁) (hE := HoledCylinder.finrank_cylinder)
      (hE' := HoledCylinder.finrank_cylinder) (he := isLocalFrameOn_cylinderFrame hf)
      (he' := isLocalFrameOn_cylinderFrame hf) hg hr, key.1, key.2⟩
  have hmk : ∀ x, C.base (m (k x)) = (φ (C'.base x).1, (C'.base x).2) := fun x =>
    (hmb (k x)).trans (congrArg (fun p : ℝ × N => (φ p.1, p.2)) (hk x))
  have hmk₀ : ∀ x, (C'.base x).1 < 0 → C.base (m (k x)) = (t + c * (C'.base x).1, (C'.base x).2) :=
    fun x hx => (hmk x).trans (by rw [hφ0 _ hx.le, sub_zero])
  refine ⟨L, H', m ∘ k, t, c, rfl, hLp, hc0, by linarith, by linarith,
    fun h' hh' => by linarith [huL h' hh'],
    hm.comp hkp, (hmv v hv hv1).comp hkv hm hkp, hmk₀, fun y hy => ?_⟩
  have h2 : ((C.base y).1 - t) / c ∈ Ioo (-1 : ℝ) 0 :=
    ⟨(lt_div_iff₀ hc0).2 (by linarith [hy.1]), div_neg_of_neg_of_pos (by linarith [hy.2]) hc0⟩
  obtain ⟨x, hx⟩ := HoledCylinder.range_base.symm.subset (H'.mem_part hf h2 (C.base y).2)
  have hx0 : (C'.base x).1 < 0 := (congrArg Prod.fst hx).trans_lt h2.2
  obtain ⟨g, hg⟩ := HoledCylinder.base_eq_iff.1 (show C.base (m (k x)) = C.base y from by
    rw [hmk₀ x hx0, show C'.base x = _ from hx]
    exact Prod.ext (by field_simp; ring) rfl)
  exact ⟨g • x, ((hm.comp hkp).map_smul g x).trans hg, by rwa [HoledCylinder.base_smul]⟩

end FurtherProofs.PropertyP
