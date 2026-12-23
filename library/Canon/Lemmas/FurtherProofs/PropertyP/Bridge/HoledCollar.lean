/-
The product of a surface and a disc with holes in a cylinder with holes along one fibre.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.LastPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckMap
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Stacks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc

/-!
# Three holes along one fibre

A cylinder with three holes along one fibre of a map to the circle, at different times, contains the
product of the fibre and a disc with three holes, if everything is a product next to the fibre.
Insertions along the fibre before the holes can be moved into the disc, so growing numbers of the
cylinder are seen in the disc.

## Main results

* `FurtherProofs.PropertyP.IsProductCollar.exists_discIn`: the disc with three holes.
* `FurtherProofs.PropertyP.IsStack.number_disc`: the insertions in the disc.
* `FurtherProofs.PropertyP.IsProductCollar.isDiscVisible_of_stack`: the surface is visible in the
  disc with three holes.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {K : SurfaceNeck} {J : K × ℝ → N} {ρ ε : ℝ}
  {v : N → ℍ[ℝ]}

/-- **The disc with three holes in a collar.** -/
theorem IsProductCollar.exists_discIn
    (H : IsStack a b ((1 / 2 - ε / 4, E) :: (1 / 2, E) :: (1 / 2 + ε / 4, E) :: L))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hL : ∀ h ∈ L, 1 / 2 + ε ≤ h.1) (hJ : IsCollar E J ρ)
    (hp : IsProductCollar J ρ K.normal K.tangent f v a b) (haK : ∀ s, a (J (s, 0)) = K.left s)
    (hbK : ∀ s, b (J (s, 0)) = K.right s) (hε : 0 < ε) (hε1 : ε < 1 / 2) (hερ : ε < ρ) :
    ∃ k : K.disc ![-1 / 4, 0, 1 / 4] → (H.cylinder hf).piece, Piece.IsPart k ∧
      Piece.CarriesField k (fun x => normalField K.normal (K.discBase _ x).2)
        (fun x => v ((H.cylinder hf).base x).2) ∧
      ∀ x, (H.cylinder hf).base (k x) = (1 / 2 + ε * (K.discBase _ x).1.re,
        J ((K.discBase _ x).2, ε * (K.discBase _ x).1.im)) := by
  set c : Fin 3 → ℝ := ![-1 / 4, 0, 1 / 4]
  have hc : c 0 = -1 / 4 ∧ c 1 = 0 ∧ c 2 = 1 / 4 := ⟨rfl, rfl, rfl⟩
  let C := H.cylinder hf
  let g : ℂ × K → ℝ × C := fun w => (1 / 2 + ε * w.1.re, J (w.2, ε * w.1.im))
  have hre : ∀ w ∈ K.discRegion c, |ε * w.1.re| < ε := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε ((Complex.abs_re_le_norm _).trans_lt hw.1)
  have him : ∀ w ∈ K.discRegion c, |ε * w.1.im| < ε := fun w hw => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε ((Complex.abs_im_le_norm _).trans_lt hw.1)
  have him' : ∀ w ∈ K.discRegion c, ε * w.1.im ∈ Ioo (-ρ) ρ := fun w hw =>
    abs_lt.1 ((him w hw).trans hερ)
  have hole : ∀ i, IsSquareTimes (K.discRegion c : Set (ℂ × K)) (fun w => w.1 - c i) fun w =>
      (1 - (ε * (w.1.re - c i) : ℝ)) - (1 + (ε * (w.1.re - c i) : ℝ)) *
        E (J (w.2, ε * w.1.im)) := fun i => by
    obtain ⟨r, hr, h⟩ := (hJ.mono hε hερ.le).isSquareTimes_hole (by linarith [Real.two_le_pi])
      (U := {w | w.1 ≠ 0 ∧ |ε * w.1.im| < ε}) hε fun w hw => hw
    have h1 : ∀ w ∈ K.discRegion c, (w.1 - c i, w.2) ∈ {w : ℂ × K | w.1 ≠ 0 ∧ |ε * w.1.im| < ε} :=
      fun w hw => ⟨sub_ne_zero.2 (hw.2 i), by simpa using him w hw⟩
    exact ⟨fun w => r (w.1 - c i, w.2), hr.comp (by fun_prop) h1, fun w hw => by
      simpa using h _ (h1 w hw)⟩
  obtain ⟨r, hrc, hr⟩ : ∃ r : Fin 2 → ℂ × K → ℂ, (∀ i, ContinuousOn (r i) (K.discRegion c)) ∧
      ∀ i, ∀ w ∈ K.discRegion c, r i w ≠ 0 ∧ C.label i (g w) = r i w ^ 2 * K.discLabel c i w := by
    have h3 : IsSquareTimes (K.discRegion c : Set (ℂ × K)) (fun _ => 1) fun w =>
        stackHole L (g w) :=
      isSquareTimes_stackHole (t := fun w : ℂ × K => 1 / 2 + ε * w.1.re)
        (y := fun w : ℂ × K => J (w.2, ε * w.1.im)) (by fun_prop)
        (hJ.contMDiff.continuous.comp (by fun_prop)).continuousOn fun h hh =>
          ⟨(H.hole _ (by simp [hh])).2, fun w hw =>
            (add_lt_add_right ((le_abs_self _).trans_lt (hre w hw)) _).trans_le (hL h hh)⟩
    obtain ⟨r, hr, h⟩ := (hole 0).mul ((hole 1).mul ((hole 2).mul h3))
    refine ⟨![r, fun _ => 1], Fin.forall_fin_two.2 ⟨hr, continuousOn_const⟩, Fin.forall_fin_two.2
      ⟨fun w hw => ⟨(h w hw).1, ?_⟩, fun w hw => ⟨one_ne_zero, ?_⟩⟩⟩
    · show a (J (w.2, ε * w.1.im)) * stackHole ((1 / 2 - ε / 4, E) :: (1 / 2, E) ::
        (1 / 2 + ε / 4, E) :: L) (g w) = r w ^ 2 * (K.left w.2 * ∏ i, (w.1 - c i))
      rw [hp.left_eq _ _ (him' w hw), haK, mul_left_comm, Fin.prod_univ_three]
      have h4 := (h w hw).2
      beta_reduce at h4
      rw [mul_one, ← mul_assoc (w.1 - c 0 : ℂ)] at h4
      rw [← h4]
      simp only [stackHole, List.map_cons, List.prod_cons, hc, g]
      push_cast
      ring
    · show b (J (w.2, ε * w.1.im)) = 1 ^ 2 * K.right w.2
      rw [hp.right_eq _ _ (him' w hw), hbK, one_pow, one_mul]
  have hg : MapsTo g (K.discRegion c) C.part := fun w hw => by
    have h1 := abs_lt.1 (hre w hw)
    refine ⟨⟨⟨?_, ?_⟩, trivial⟩, fun h0 => ?_⟩
    · show -1 < 1 / 2 + ε * w.1.re
      linarith
    · show 1 / 2 + ε * w.1.re < 1
      linarith
    · obtain ⟨h2, h3⟩ := hr 0 w hw
      refine mul_ne_zero (pow_ne_zero 2 h2) ((K.isLabelling_disc c).ne_zero 0 w hw)
        (h3.symm.trans ?_)
      exact mul_eq_zero_of_right _ h0
  let γ : ℂ → ℂ := fun z => 1 / 2 + ε * z
  have hγ : ∀ z, HasDerivAt γ ε z := fun z => by
    simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (ε : ℂ)).const_add (1 / 2 : ℂ)
  have hγ' : ∀ z, γ z = ⟨1 / 2 + ε * z.re, ε * z.im⟩ := fun z =>
    Complex.ext (by simp [γ]) (by simp [γ])
  refine Exists.imp (fun k hk => ⟨hk.2.1, hk.2.2, hk.1⟩) <|
    IsLabelling.exists_map_of_plane (hA := K.isLabelling_disc c)
      (hE := SurfaceNeck.finrank_neck) (he := K.isLocalFrameOn) (hA' := C.isLabelling)
      (hE' := HoledCylinder.finrank_cylinder) (he' := isLocalFrameOn_cylinderFrame C.isLocalFrameOn)
      (g := g) hg (B := fun w => planeDeriv γ w.1) (s := fun w => normalField K.normal w.2)
      (s' := fun p => v p.2) (c := fun _ => 1) (a := r)
      (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
      (fun w _ => K.isStableFrame.normal_mul_self w.2) (fun w hw => ?_) (fun w hw w' hw' h => ?_)
      (fun w _ => ?_) contMDiffOn_const (fun _ _ => one_ne_zero) (fun w _ => ?_)
      (fun w hw => hp.field_eq _ _ (him' w hw)) hrc fun i w hw => ?_
  · refine (hp.isPlaneAt_plane hJ (γ := γ) (by fun_prop) ?_ w.2).congr (.of_forall fun w => ?_)
    · rw [hγ']
      exact (him w hw).trans hερ
    · simp only [hγ']
      rfl
  · have h1 := mul_left_cancel₀ hε.ne' (add_left_cancel (congrArg Prod.fst h))
    have h2 := hJ.injOn ⟨mem_univ _, him' w hw⟩ ⟨mem_univ _, him' w' hw'⟩
      (congrArg Prod.snd h)
    exact Prod.ext (Complex.ext h1 (mul_left_cancel₀ hε.ne' (congrArg Prod.snd h2)))
      (congrArg Prod.fst h2)
  · rw [planeDeriv_eq_complexMatrix (hγ _), det_complexMatrix]
    have := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hε.ne')
    positivity
  · rw [planeDeriv_eq_complexMatrix (hγ _)]
    simp [complexMatrix, Matrix.trace_fin_two_of, hε.le]
  · rw [← (hr i w hw).2, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (C.isLabelling.ne_zero i _ (hg hw))

/-- **The last insertions are moved into the disc.** -/
theorem IsStack.number_disc {n : Counting} (hn : IsInvariant n)
    (H : IsStack a b ((1 / 2 - ε / 4, E) :: (1 / 2, E) :: (1 / 2 + ε / 4, E) :: L))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hL : ∀ h ∈ L, 1 / 2 + ε ≤ h.1) (hJ : IsCollar E J ρ) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hερ : ε < ρ) {X : TwistedSpace} (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece}
    (hj : (H.cylinder hf).IsIn v X j) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {k : K.disc ![-1 / 4, 0, 1 / 4] → (H.cylinder hf).piece} (hk : Piece.IsPart k)
    (hkb : ∀ x, (H.cylinder hf).base (k x) = (1 / 2 + ε * (K.discBase _ x).1.re,
      J ((K.discBase _ x).2, ε * (K.discBase _ x).1.im))) (hE : IsCircleMap E)
    (w : List {E : N → ℂ // IsCircleMap E}) (m : ℕ) :
    H.number hf n hj l (w ++ List.replicate m ⟨E, hE⟩) =
      n X (SurfaceNeck.discPlaces (hj.isPart.comp hk) m ++
        (((H.slab hf).map hj.isPart).places 0 (w.map (H.angle hf hj)) ++ l)) := by
  have hπ := Real.two_le_pi
  have hεπ : ε < Real.pi := by linarith
  obtain ⟨hW, hθ⟩ := hE.contMDiffOn_arg hεπ.le
  have hc := (HoledCylinder.isPlaneMap (C := H.cylinder hf) hW hθ
    fun K hK hK' => hE.isCompact_arg hεπ.le hK hK').map hj.isPart
  have hexp : ∀ y, E y = Complex.exp ((E y).arg * Complex.I) := fun y => by
    simpa [hE.norm_eq_one] using (Complex.norm_mul_exp_arg_mul_I (E y)).symm
  set P := SurfaceNeck.discPlaces (hj.isPart.comp hk) m
  have hP : P.length = m := by simp [P, SurfaceNeck.discPlaces]
  let F : {E : N → ℂ // IsCircleMap E} := ⟨fun y => E y *
    Complex.exp ((Real.pi - ε / 2 : ℝ) * Complex.I),
      hE.mul (IsCircleMap.exp (f := fun _ => Real.pi - ε / 2) contMDiff_const)⟩
  rw [H.number_append_replicate_congr hf hn hX hj hl hlj w m (E := ⟨E, hE⟩) (F := F) fun y => rfl,
    ← hP]
  set C : X.toPiece → ℂ := Function.extend j (fun x => (((E ((H.cylinder hf).base x).2).arg : ℂ) +
    ((H.cylinder hf).base x).1 * Complex.I)) 0
  set V : Set X.toPiece := j '' {x | ((H.cylinder hf).base x).2 ∈ {y | |(E y).arg| < ε}}
  have hC : ∀ x, C (j x) = (E ((H.cylinder hf).base x).2).arg +
      ((H.cylinder hf).base x).1 * Complex.I := fun x => hj.isPart.injective.extend_apply _ _ x
  -- the places in the disc
  have hk1 : ∀ x, |ε * (K.discBase ![-1 / 4, 0, 1 / 4] x).1.im| < ε := fun x => by
    rw [abs_mul, abs_of_pos hε]
    exact mul_lt_of_lt_one_right hε ((Complex.abs_im_le_norm _).trans_lt (IsLabelling.base_mem x).1)
  have hkE : ∀ x, (E ((H.cylinder hf).base (k x)).2).arg = ε * (K.discBase _ x).1.im := fun x => by
    rw [hkb]
    exact hJ.arg_apply hJ.le_pi _ (abs_lt.1 ((hk1 x).trans hερ))
  have hkC : ∀ x, C ((j ∘ k) x) = (1 / 2 + ε * K.discPlane _ x) * Complex.I := fun x => by
    rw [Function.comp_apply, hC, hkE, hkb]
    apply Complex.ext <;> simp [SurfaceNeck.discPlane]
  have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  have hPz : ∀ i, (((K.isPlaneMap_discPlane ![-1 / 4, 0, 1 / 4]).place
      (SurfaceNeck.slotTime_mem_disc _ i)).map (hj.isPart.comp hk)).IsPoint C V
        (ε * slotTime i + 1 / 2 * Complex.I) := fun i => by
    obtain ⟨A, hA, hA'⟩ := exists_hasStrictFDerivAt (κ := fun z : ℂ => -Complex.I / ε * z)
      (z := ε * slotTime i + 1 / 2 * Complex.I) ((hasStrictDerivAt_id _).const_mul _)
      (by simp [hε'])
    refine Place.isPoint_map (hj.isPart.comp hk)
      (Q := fun z => -Complex.I / ε * z - 1 / (2 * ε) + slotTime i * Complex.I) ?_
      ((hA.hasFDerivAt.sub_const _).add_const _) hA' (fun x hx => ?_) fun y hy hyz => ?_
    · field_simp
      linear_combination -Complex.I_sq
    · rw [IsPlaneMap.zeros_place] at hx
      refine ⟨⟨k x, ?_, rfl⟩, ?_, .of_forall fun x => ?_⟩
      · show |(E ((H.cylinder hf).base (k x)).2).arg| < ε
        rw [hkE]
        exact hk1 x
      · rw [hkC, hx.2]
        linear_combination -ε * slotTime i * Complex.I_sq
      · rw [hkC]
        simp only [IsPlaneMap.place]
        field_simp
        linear_combination (1 + 2 * ε * K.discPlane _ x) * Complex.I_sq
    · obtain ⟨y, hy, rfl⟩ := hy
      rw [hC] at hyz
      have h3 := congrArg Complex.re hyz
      have h4 := congrArg Complex.im hyz
      simp at h3 h4
      obtain ⟨s, hs⟩ := hJ.exists_eq _ (hy.trans hερ)
      obtain ⟨x, hx⟩ := SurfaceNeck.exists_discBase_eq (c := ![-1 / 4, 0, 1 / 4])
        (w := slotTime i * Complex.I)
        (by simpa using (SurfaceNeck.slotTime_mem_disc ![-1 / 4, 0, 1 / 4] i).1)
        (fun i' h => (slotTime_mem i).1.ne' (by simpa using congrArg Complex.im h)) s
      have h5 : (H.cylinder hf).base (k x) = (H.cylinder hf).base y := by
        rw [hkb, hx]
        refine Prod.ext (by simp [h4]) (Eq.trans ?_ hs)
        simp [h3]
      obtain ⟨g, rfl⟩ := HoledCylinder.base_eq_iff.1 h5
      refine ⟨g • x, ?_, congrArg j (hk.map_smul g x)⟩
      rw [IsPlaneMap.zeros_place]
      refine ⟨trivial, ((K.isPlaneMap_discPlane _).apply_smul g trivial).trans ?_⟩
      simp [SurfaceNeck.discPlane, hx]
  refine H.number_append_replicate hf hn hX hj hl hlj hc
    (SurfaceNeck.isSeparated_discPlaces _ m) (fun p hp x hx => ?_) (fun i p hp p' hp' => ?_) w
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp
    rw [(hPz i).zeros_eq] at hx
    obtain ⟨⟨x, hx, rfl⟩, h3⟩ := hx
    refine ⟨mem_range_self x, fun ⟨x', hx', h4⟩ => ?_⟩
    rw [hj.isPart.injective h4] at hx'
    rw [hC] at h3
    have h5 : ((H.cylinder hf).base x).1 = 1 / 2 := by simpa using congrArg Complex.im h3
    have h6 : ((H.cylinder hf).base x).1 < 0 := hx'.2
    linarith
  · have harg : ∀ {t : ℝ}, |t| < Real.pi → (Complex.exp (t * Complex.I)).arg = t := fun ht => by
      obtain ⟨h1, h2⟩ := abs_lt.1 ht
      rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith
    have hF : ∀ x, -F.1 ((H.cylinder hf).base x).2 = Complex.exp
        (((E ((H.cylinder hf).base x).2).arg - ε / 2 : ℝ) * Complex.I) := fun x => by
      refine (congrArg (fun z => -(z * _)) (hexp _)).trans ?_
      rw [← Complex.exp_add, ← Complex.exp_sub_pi_mul_I]
      congr 1
      push_cast
      ring
    obtain ⟨t, ht, h2⟩ := H.exists_isPoint_of_eventually hf hj F
      (κ := fun w => ε / 2 + w * Complex.I) (c := C) (V := V)
      (fun t ht => exists_hasStrictFDerivAt
        (((hasStrictDerivAt_id _).mul_const Complex.I).const_add _) (by simp)) (fun x hx hx1 => by
          have h1 : (E ((H.cylinder hf).base x).2).arg = ε / 2 := by
            rw [← neg_inj, hF, neg_neg] at hx1
            rw [← harg (t := ε / 2) (abs_lt.2 ⟨by linarith, by linarith⟩)]
            refine congrArg Complex.arg ((hexp _).trans ?_)
            rw [← one_mul (Complex.exp ((ε / 2 : ℝ) * _)), ← hx1, ← Complex.exp_add]
            congr 1
            push_cast
            ring
          have h2 : j x ∈ V := ⟨x, by
            show |(E ((H.cylinder hf).base x).2).arg| < ε
            rw [h1, abs_of_pos (half_pos hε)]
            exact half_lt_self hε, rfl⟩
          refine ⟨h2, ?_⟩
          filter_upwards [(hc.isOpen.preimage hj.isPart.contMDiff.continuous).mem_nhds h2]
            with x' ⟨y, (hy : |(E ((H.cylinder hf).base y).2).arg| < ε), hyx⟩
          rw [hj.isPart.injective hyx] at hy
          have h3 := abs_lt.1 hy
          rw [hC, hF, harg (abs_lt.2 ⟨by linarith, by linarith⟩)]
          push_cast
          linear_combination ((E ((H.cylinder hf).base x').2).arg - ε / 2) * Complex.I_sq)
      (by
        rintro _ ⟨x, hx, rfl⟩ t ht h3
        rw [hC] at h3
        have h4 := congrArg Complex.re h3
        have h5 := congrArg Complex.im h3
        simp at h4 h5
        refine ⟨x, h5, ?_, rfl⟩
        rw [← neg_inj, hF, h4]
        simp) hp
    obtain ⟨i', -, rfl⟩ := List.mem_map.1 hp'
    have hS : Convex ℝ (Ioo 0 ε ×ℂ Ioc (-1) (1 / 2)) :=
      ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
        ((convex_Ioc _ _).linear_preimage Complex.imLm)
    obtain ⟨h3, h4⟩ := slotTime_mem i'
    refine ⟨_, _, (hS.segment_subset ⟨?_, ?_⟩ ⟨?_, ?_⟩).trans fun z hz => ⟨?_, fun y hy h5 => ?_⟩,
      h2, hPz i'⟩
    · simpa using hε
    · simpa using ⟨ht.1, by linarith [ht.2]⟩
    · simpa [hε] using ⟨h3, h4⟩
    · norm_num
    · exact ⟨by linarith [hz.1.1], hz.1.2⟩
    · have h6 : E y ≠ 1 := fun h6 => hz.1.1.ne (by rw [← h5, h6, Complex.arg_one])
      refine H.mem_part_of_forall hf ⟨hz.2.1, by linarith [hz.2.2]⟩ fun h hh h7 h8 => ?_
      simp only [List.mem_cons] at hh
      rcases hh with rfl | rfl | rfl | hh
      exacts [h6 h7, h6 h7, h6 h7, by linarith [hL h hh, hz.2.2]]

/-- A surface with three holes along it is visible in the disc with three holes. -/
theorem IsProductCollar.isDiscVisible_of_stack {n : Counting} (hn : IsInvariant n) {α : ℝ}
    (H : IsStack a b ((1 / 2 - ε / 4, E) :: (1 / 2, E) :: (1 / 2 + ε / 4, E) :: L))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hL : ∀ h ∈ L, 1 / 2 + ε ≤ h.1) (hJ : IsCollar E J ρ)
    (hp : IsProductCollar J ρ K.normal K.tangent f v a b) (haK : ∀ s, a (J (s, 0)) = K.left s)
    (hbK : ∀ s, b (J (s, 0)) = K.right s) (hε : 0 < ε) (hε1 : ε < 1 / 2) (hερ : ε < ρ)
    {X : TwistedSpace} (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece}
    (hj : (H.cylinder hf).IsIn v X j) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) {w : List {E : N → ℂ // IsCircleMap E}}
    {F : {E : N → ℂ // IsCircleMap E}} {τ : ℝ}
    (hF : ∀ y, F.1 y = E y * Complex.exp (τ * Complex.I)) (hg : HasGrowth (α * K.complexity / 2)
      fun m => H.number hf n hj l (w ++ List.replicate m F)) :
    K.IsDiscVisible ![-1 / 4, 0, 1 / 4] n α := by
  obtain ⟨k, hk, hkv, hkb⟩ := hp.exists_discIn H hf hL hJ haK hbK hε hε1 hερ
  refine ⟨X, j ∘ k, ⟨hj.isPart.comp hk, hj.carriesField.comp hkv hj.isPart hk⟩, _, hX, ?_,
    H.disjoint_zeros hf hj hlj (fun x => ?_) (k := 0) (w := w.map (H.angle hf hj)), ?_⟩
  · exact Slab.isSeparated_places hl fun p hp x hx hxS =>
      (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  · rw [hkb]
    have h1 : ‖(K.discBase ![-1 / 4, 0, 1 / 4] x).1‖ < 1 := (IsLabelling.base_mem x).1
    have h2 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)
    show 0 ≤ 1 / 2 + ε * (K.discBase ![-1 / 4, 0, 1 / 4] x).1.re
    nlinarith
  · have hE : IsCircleMap E := (H.hole _ List.mem_cons_self).2
    have h1 : ∀ m, H.number hf n hj l (w ++ List.replicate m F) =
        n X (SurfaceNeck.discPlaces (hj.isPart.comp hk) m ++ (((H.slab hf).map hj.isPart).places 0
          (w.map (H.angle hf hj)) ++ l)) := fun m => by
      rw [← H.number_disc hn hf hL hJ hε hε1 hερ hX hj hl hlj hk hkb hE w m,
        H.number_append_replicate_congr hf hn hX hj hl hlj w m (E := ⟨E, hE⟩) (F := F) hF]
    simpa only [h1] using hg

end FurtherProofs.PropertyP
