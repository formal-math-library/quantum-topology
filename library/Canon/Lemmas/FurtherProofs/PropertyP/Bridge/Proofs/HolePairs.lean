/-
Pairs of holes are inserted into a cylinder of a twisted space one after the other.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartSymm
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.LateSlices
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StackInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StackNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CrossedNecks

/-!
# Pairs of holes

A twisted space contains a cylinder over the product of a surface and a circle, and copies of the
surface in a late slice give a number which is not zero.  If there are closed cylinders with two
holes along the same surface for which this holds as well, then pairs of holes may be inserted one
after the other.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsLateSlice.exists_insertion`: one more pair of holes.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_isLateSlice_pairs`: any list of pairs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {a b : N → ℂ} {L : List (ℝ × (N → ℂ))} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {v : N → ℍ[ℝ]}

/-- **Thinner slices.** -/
theorem SurfaceNeck.IsLateSlice.exists_third {H : IsStack a b L} {X : TwistedSpace}
    {j : (H.cylinder hf).piece → X.toPiece} {k : K.piece → (X.relabel swapSigns).toPiece} {s ε : ℝ}
    (h : K.IsLateSlice J hf v H j k s ε) : ∃ k', K.IsLateSlice J hf v H j k' s (ε / 3) := by
  have hk := h.isIn_neck.isPart
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨σ, hσ, hσv, hσb⟩ := K.exists_subNeck h0
  have h1 {x : K.piece} (hx : ‖K.plane x‖ = 1) : ∃ g : Fin 2 → ℤˣ, g • x = σ x := by
    refine SurfaceNeck.base_eq_iff.1 ?_
    rw [hσb]
    refine Prod.ext ?_ rfl
    have h2 := Complex.sq_norm (K.plane x)
    rw [hx, Complex.normSq_apply] at h2
    show K.plane x = subPlane 0 (K.plane x)
    rw [subPlane, show (K.plane x).re ^ 2 + (K.plane x).im ^ 2 = 1 by linarith]
    simp
  have h2 (g : Fin 2 → ℤˣ) (x : K.piece) : K.plane (g • x) = K.plane x :=
    congrArg Prod.fst (SurfaceNeck.base_smul g x)
  have hk' : K.IsIn (X.relabel swapSigns) (k ∘ σ) :=
    ⟨hk.comp hσ, h.isIn_neck.carriesField.comp hσv hk hσ⟩
  refine ⟨k ∘ σ, { h with
    isIn_neck := hk'
    isConnected_cut := K.isConnected_cut_congr hk _ (Subset.antisymm ?_ ?_) h.isConnected_cut
    isPolar := fun x _ => ?_
    pos := by linarith [h.pos]
    add_le := by linarith [h.pos, h.add_le]
    hole_le := fun q hq => by linarith [h.pos, h.hole_le q hq]
    exists_number_ne_zero := ?_ }⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := h1 hx
    refine ⟨g⁻¹ • x, (congrArg norm (h2 _ x)).trans hx, congrArg k ?_⟩
    rw [hσ.map_smul, ← hg, inv_smul_smul]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := h1 hx
    exact ⟨σ x, by rw [← hg, mem_ofPred_eq, h2, hx], rfl⟩
  · obtain ⟨y, hy, hyb⟩ := h.isPolar (σ x) trivial
    have h3 : annulusMap J s ε (K.base (σ x)) = (s + ε * Real.log ‖subPlane 0 (K.plane x)‖,
        J ((K.base x).2, (subPlane 0 (K.plane x)).arg)) := by rw [hσb, annulusMap]
    rw [log_norm_subPlane (SurfaceNeck.plane_ne_zero x), subPlane,
      Complex.arg_real_mul _ (Real.exp_pos _)] at h3
    refine ⟨y, hy, hyb.trans (h3.trans (congrArg (·, _) ?_))⟩
    show _ = s + ε / 3 * Real.log ‖K.plane x‖
    ring
  · obtain ⟨m, hm⟩ := h.exists_number_ne_zero
    have h3 := SurfaceNeck.number_subNeck isInvariant_number (h.isConnected.relabel _) hk hσ h0 hσb
      (l := []) .nil (by simp) (m + 1)
    rw [List.append_nil, List.append_nil] at h3
    exact ⟨m, h3 ▸ hm⟩

/-- Slices may be as thin as one likes. -/
theorem SurfaceNeck.IsLateSlice.exists_lt {H : IsStack a b L} {X : TwistedSpace}
    {j : (H.cylinder hf).piece → X.toPiece} {k : K.piece → (X.relabel swapSigns).toPiece} {s ε : ℝ}
    (h : K.IsLateSlice J hf v H j k s ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k' ε', ε' < δ ∧ K.IsLateSlice J hf v H j k' s ε' := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ h.pos) (show (3 : ℝ)⁻¹ < 1 by norm_num)
  have h1 (m : ℕ) : ∃ k', K.IsLateSlice J hf v H j k' s (3⁻¹ ^ m * ε) := by
    induction m with
    | zero => exact ⟨k, by simpa using h⟩
    | succ m ih =>
      obtain ⟨k', hk'⟩ := ih
      simpa [pow_succ', mul_assoc, div_eq_inv_mul] using hk'.exists_third
  obtain ⟨k', hk'⟩ := h1 n
  exact ⟨k', _, (lt_div_iff₀ h.pos).1 hn, hk'⟩

/-- Connected pieces stay connected if the group acts through an automorphism. -/
theorem Piece.IsConnected.relabel {G : Type} [Group G] {q : G → ℍ[ℝ]} {W : Piece G q}
    (hW : W.IsConnected) (σ : G ≃* G) : (W.relabel σ).IsConnected := fun U hU h =>
  hW U hU fun g x hx => by
    have h1 : σ (σ.symm g) • (x : W) ∈ U := h (σ.symm g) x hx
    rwa [σ.apply_symm_apply] at h1

/-- A neck stays one if the labels are exchanged twice. -/
theorem SurfaceNeck.IsIn.swap {Y : TwistedSpace} {k : K.piece → Y.toPiece} (hk : K.IsIn Y k) :
    K.IsIn ((Y.relabel swapSigns).relabel swapSigns) k :=
  ⟨(hk.isPart.relabel swapSigns).swap, (hk.carriesField.relabel swapSigns).swap⟩

/-- The copies of the surface in a neck if the labels are exchanged twice. -/
theorem SurfaceNeck.places_swap {Y : TwistedSpace} {k : K.piece → Y.toPiece} (hk : K.IsIn Y k)
    (m : ℕ) : K.places (X := (Y.relabel swapSigns).relabel swapSigns) hk.swap.isPart m =
      ((K.places hk.isPart m).map (Place.relabel swapSigns)).map (Place.relabel swapSigns) := by
  refine Eq.trans ?_ ((Slab.places_relabel (S := (K.slab.map hk.isPart).relabel swapSigns) swapSigns
    0 (List.replicate m (Slab.relabelAngle _ ⟨_, K.isAngle_slab.map hk.isPart⟩))).trans ?_)
  · rw [List.map_replicate]
    rfl
  · rw [← List.map_replicate, Slab.places_relabel]
    rfl

/-- The numbers with copies of the surface in two necks if the labels are exchanged twice. -/
theorem SurfaceNeck.number_swap {Y : TwistedSpace} (hY : Y.IsConnected) {k k' : K.piece → Y.toPiece}
    (hk : K.IsIn Y k) (hk' : K.IsIn Y k') {m m' : ℕ}
    (h : IsSeparated (K.places hk.isPart m ++ K.places hk'.isPart m')) :
    number ((Y.relabel swapSigns).relabel swapSigns)
      (K.places hk.swap.isPart m ++ K.places hk'.swap.isPart m') =
        number Y (K.places hk.isPart m ++ K.places hk'.isPart m') :=
  (congrArg (number _) ((congrArg₂ _ (places_swap hk m) (places_swap hk' m')).trans
    (List.map_append.symm.trans (congrArg _ List.map_append.symm)))).trans
      ((number_relabel swapSigns (hY.relabel _) (h.relabel _)).trans (number_relabel _ hY h))

/-- **A neck gives a cylinder without holes.** -/
theorem SurfaceNeck.exists_isLateSlice (H : IsStack a b []) (hJ : IsCircleProduct J)
    (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) {Y : TwistedSpace}
    (hY : Y.IsConnected) {k : K.piece → Y.toPiece} (hk : K.IsIn Y k)
    (hkc : (K.cut hk.isPart).IsConnected) (hm : ∃ m, number Y (K.places hk.isPart (m + 1)) ≠ 0) :
    ∃ j : (H.cylinder hf).piece → (Y.relabel swapSigns).toPiece,
      K.IsLateSlice J hf v H j k 0 1 := by
  obtain ⟨n, hn, hnv, hnb⟩ := H.exists_sliceNeck hf hJ hF hp hz (L₁ := []) (L₂ := []) rfl one_pos
    (t := 0) (by norm_num) (by norm_num) (by simp) (by simp) (by simpa using ha) hb
  have hns : Function.Surjective n := fun y => by
    obtain ⟨x, hx⟩ := hJ.exists_annulusMap_eq_of_mem (s := 0) one_pos (by
      simpa using (HoledCylinder.base_mem (C := H.cylinder hf) y).1.1) ((H.cylinder hf).base y).2
    obtain ⟨g, hg⟩ := HoledCylinder.exists_smul_eq_of_base_eq (σ := swapSigns) .id y (n x)
      (hx.symm.trans (hnb x).symm)
    exact ⟨g • x, (hn.map_smul g x).trans hg.symm⟩
  obtain ⟨g, hg, hgn, hng⟩ := hn.exists_symm hns
  have h1 := Piece.IsPart.swap (X := (H.cylinder hf).piece) (hk.isPart.comp hg)
  have h2 := Piece.CarriesField.swap (X := (H.cylinder hf).piece)
    (hk.carriesField.comp (hnv.symm hn hg hgn hng) hk.isPart hg)
  refine ⟨k ∘ g, {
    isConnected := hY.relabel _
    isIn := ⟨h1, h2⟩
    isIn_neck := hk.swap
    isConnected_cut := (hkc.relabel swapSigns).relabel swapSigns
    isPolar := fun x _ => ⟨n x, congrArg k (hgn x), hnb x⟩
    nonneg := le_rfl
    pos := one_pos
    add_le := by simp
    hole_le := by simp
    exists_number_ne_zero := ?_ }⟩
  obtain ⟨m, hm⟩ := hm
  have h3 := SurfaceNeck.number_swap hY hk hk (m := m + 1) (m' := 0)
    ((List.append_nil _).symm ▸ SurfaceNeck.isSeparated_places hk.isPart (m + 1))
  exact ⟨m, fun h => hm <| (congrArg _ (List.append_nil _).symm).trans
    (h3.symm.trans ((congrArg _ (List.append_nil _)).trans h))⟩

section Step

variable {L₀ : List (ℝ × (N → ℂ))} {s ε c : ℝ} {H₁ : IsStack a b L} {H₀ : IsStack a b L₀}
  {X₁ X₀ : TwistedSpace} {j₁ : (H₁.cylinder hf).piece → X₁.toPiece}
  {j₀ : (H₀.cylinder hf).piece → X₀.toPiece} {k₁ : K.piece → (X₁.relabel swapSigns).toPiece}
  {k₀ : K.piece → (X₀.relabel swapSigns).toPiece}

/-- **One more pair of holes.** -/
theorem SurfaceNeck.IsLateSlice.exists_insertion (hK : K.complexity = 2) {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate number R) (hR : R ≠ 0)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b)
    (hL₁ : IsSquareTimes univ (fun _ => 1) fun y => (L.map fun h => h.2 y).prod)
    (hL₀ : IsSquareTimes univ (fun _ => 1) fun y => (L₀.map fun h => h.2 y).prod)
    (h₁ : K.IsLateSlice J hf v H₁ j₁ k₁ s ε) (h₀ : K.IsClosing J hf v H₀ j₀ k₀ c)
    {g : K → ℂ} (hg : PropertyP.IsCrossing g fun s => b (J (s, 0)))
    (hL₁t : L.Pairwise fun h h' => h.1 < h'.1) (hL₀t : L₀.Pairwise fun h h' => h.1 < h'.1)
    (hL₀z : ∀ h ∈ L₀, h.2 = z ∨ h.2 = g ∘ p * z) (hsc : s + 2 * (ε / c) + ε ≤ 1) :
    ∃ (Y : TwistedSpace) (H : IsStack a b (L ++ insertedHoles L₀ s (ε / c)))
      (j : (H.cylinder hf).piece → Y.toPiece) (k : K.piece → (Y.relabel swapSigns).toPiece),
      (L ++ insertedHoles L₀ s (ε / c)).Pairwise (fun h h' => h.1 < h'.1) ∧
        K.IsLateSlice J hf v H j k (s + 2 * (ε / c)) ε := by
  let X (i : Bool) : TwistedSpace := Bool.rec X₁ X₀ i
  let k (i : Bool) : K.piece → ((X i).relabel swapSigns).toPiece := match i with
    | false => k₁
    | true => k₀
  obtain ⟨Z, e, hZ, -⟩ := TwistedSpace.exists_isSum fun i => (X i).relabel swapSigns
  have hX : ∀ i, (X i).IsConnected := Bool.forall_bool.2 ⟨h₁.isConnected, h₀.isConnected⟩
  have hk : ∀ i, K.IsIn ((X i).relabel swapSigns) (k i) :=
    Bool.forall_bool.2 ⟨h₁.isIn_neck, h₀.isIn_neck⟩
  have hkc : ∀ i, (K.cut (hk i).isPart).IsConnected :=
    Bool.forall_bool.2 ⟨h₁.isConnected_cut, h₀.isConnected_cut⟩
  obtain ⟨Y, V, hV, ι, d, H, j, hY, hι, hVe, hdc, hj, hd₀, hd₁, -⟩ := H₁.exists_insertion H₀ hJ hF
    hp hz ha hb hL₁ hL₀ hZ hX hk hkc h₁.isIn h₁.nonneg h₁.pos h₁.hole_le h₁.isPolar h₀.isIn
    h₀.mem_Ioc h₀.hole_le h₀.isPolar_inner h₀.isPolar_outer (fun x => h₀.notMem) hsc
  have hd (i : Bool) : K.IsIn Y (d i) := hι.isIn i
  have hr : 0 < ε / c := div_pos h₁.pos h₀.mem_Ioc.1
  have hεr : ε ≤ ε / c :=
    (le_div_iff₀ h₀.mem_Ioc.1).2 (mul_le_of_le_one_right h₁.pos.le h₀.mem_Ioc.2)
  have hL' : ∀ h ∈ insertedHoles L₀ s (ε / c), s + ε ≤ h.1 ∧ h.1 ≤ s + 2 * (ε / c) - ε ∧
      IsCircleMap h.2 := fun h => H₀.mem_insertedHoles hr hεr fun h hh => by
    rw [mul_div_left_comm]
    exact le_mul_of_one_le_right h₁.pos.le
      ((one_le_div₀ h₀.mem_Ioc.1).2 (by linarith [h₀.hole_le h hh]))
  have hLt : (L ++ insertedHoles L₀ s (ε / c)).Pairwise fun h h' => h.1 < h'.1 :=
    List.pairwise_append.2 ⟨hL₁t, pairwise_insertedHoles hr hL₀t, fun h hh h' hh' => by
      linarith [h₁.hole_le h hh, h₁.pos, (hL' h' hh').1]⟩
  refine ⟨Y.relabel swapSigns, H, j, d true, hLt,
    { isConnected := hY.relabel _
      isIn := hj
      isIn_neck := (hd true).swap
      isConnected_cut := ((hdc true (hd true).isPart).relabel swapSigns).relabel swapSigns
      isPolar := hd₁
      nonneg := by linarith [h₁.nonneg]
      pos := h₁.pos
      add_le := hsc
      hole_le := fun h hh => (List.mem_append.1 hh).elim
        (fun hh => by linarith [h₁.hole_le h hh, h₁.pos]) fun hh => (hL' h hh).2.1
      exists_number_ne_zero := ?_ }⟩
  obtain ⟨m, m', hm⟩ := SurfaceNeck.exists_number_exchange_ne_zero hK hB hR hZ
    (fun i => (hX i).relabel _) hY hk hkc hVe hι
    (Bool.forall_bool.2 ⟨h₁.exists_number_ne_zero, h₀.exists_number_ne_zero⟩)
  have hpart {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
      (ht' : ∀ h ∈ L ++ insertedHoles L₀ s (ε / c), t ≠ h.1) (y : N) :
      (t, y) ∈ (H.cylinder hf).part := H.mem_part_of_forall hf ht fun h hh _ => ht' h hh
  refine ⟨m' + 1 + m, fun h => hm (Eq.trans (SurfaceNeck.number_swap hY (hd false) (hd true)
    (SurfaceNeck.isSeparated_append _ (SurfaceNeck.isSeparated_places _ _) (fun q hq =>
      (hι.disjoint (by simp)).symm.mono_left (SurfaceNeck.zeros_subset_of_mem_places _ hq)) _)).symm
    ?_)⟩
  refine (SurfaceNeck.IsPolar.number_append hJ hz hj (hY.relabel _) (hLt.imp ne_of_lt) h₁.pos
    (by linarith) (fun t ht => hpart ?_ ?_) (fun t ht => hpart ?_ ?_) (fun h hh ht => ?_)
    (hd false).swap.isPart (hd true).swap.isPart hd₀ hd₁ (m + 1) (m' + 1)).trans h
  · constructor <;> linarith [ht.1, ht.2, h₁.nonneg]
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact ((h₁.hole_le h hh).trans_lt ht.1).ne'
    · exact (ht.2.trans_le (hL' h hh).1).ne
  · constructor <;> linarith [ht.1, ht.2, h₁.nonneg]
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · linarith [h₁.hole_le h hh, ht.1]
    · exact ((hL' h hh).2.1.trans_lt ht.1).ne'
  · refine hJ.isPassed (u := g ∘ p) H hf (hLt.imp ne_of_lt) (fun s t => hz (s, t))
      (fun s t => congrArg g (hp (s, t))) hg hh ?_ (.inl rfl)
    rcases List.mem_append.1 hh with hh | hh
    · linarith [h₁.hole_le h hh, ht.1, h₁.pos]
    · obtain ⟨h', hh', rfl⟩ := List.mem_map.1 hh
      exact hL₀z h' hh'

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- The product of the maps of pairs of holes is a square. -/
theorem isSquareTimes_one_pairs {w : List (N → ℂ)} (hw : ∀ h ∈ w, IsCircleMap h) :
    IsSquareTimes univ (fun _ => 1) fun y => ((w.flatMap fun h => [h, h]).map (· y)).prod := by
  induction w with
  | nil => exact ⟨fun _ => 1, continuousOn_const, by simp⟩
  | cons h w ih =>
    obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hw
    obtain ⟨r, hr, hr'⟩ := ih h2
    refine ⟨fun y => h y * r y, h1.contMDiff.continuous.continuousOn.mul hr, fun y _ =>
      ⟨mul_ne_zero (fun h0 => by simpa [h0] using h1.norm_eq_one y) (hr' y trivial).1, ?_⟩⟩
    have h3 := (hr' y trivial).2
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil] at h3 ⊢
    rw [h3]
    ring

/-- **Cylinders with many pairs of holes.** -/
theorem SurfaceNeck.exists_isLateSlice_pairs (hK : K.complexity = 2) {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate number R) (hR : R ≠ 0)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I))
    (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b)
    {g : K → ℂ} (hg : PropertyP.IsCrossing g fun s => b (J (s, 0))) (hH : IsStack a b [])
    (hD : ∀ h, h = z ∨ h = g ∘ p * z → ∃ (t t' : ℝ) (H : IsStack a b [(t, h), (t', h)])
      (X : TwistedSpace) (j : (H.cylinder hf).piece → X.toPiece)
      (k : K.piece → (X.relabel swapSigns).toPiece) (c : ℝ), t < t' ∧ K.IsClosing J hf v H j k c)
    {w : List (N → ℂ)} (hw : ∀ h ∈ w, h = z ∨ h = g ∘ p * z) :
    ∃ (L : List (ℝ × (N → ℂ))) (H : IsStack a b L) (X : TwistedSpace)
      (j : (H.cylinder hf).piece → X.toPiece) (k : K.piece → (X.relabel swapSigns).toPiece)
      (s ε : ℝ), L.map Prod.snd = (w.flatMap fun h => [h, h]) ∧
        L.Pairwise (fun h h' => h.1 < h'.1) ∧ K.IsLateSlice J hf v H j k s ε := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨_, _, _, _, _, k, _, -, h⟩ := hD z (.inl rfl)
    obtain ⟨j, hj⟩ := SurfaceNeck.exists_isLateSlice (hf := hf) hH hJ hF hp hz ha hb
      (h.isConnected.relabel _) h.isIn_neck h.isConnected_cut h.exists_number_ne_zero
    exact ⟨[], hH, _, j, k, 0, 1, rfl, .nil, hj⟩
  | append_singleton w h ih =>
    obtain ⟨L, H, X, j, k, s, ε, hL, hLt, hk⟩ := ih fun h hh => hw h (List.mem_append_left _ hh)
    have hwh := hw h (by simp)
    obtain ⟨t, t', H₀, X₀, j₀, k₀, c, ht, h₀⟩ := hD h hwh
    have hc := h₀.mem_Ioc.1
    have hs : 0 < 1 - s := by linarith [hk.add_le, hk.pos]
    obtain ⟨k', ε', hε', hk'⟩ := hk.exists_lt (div_pos hs (show 0 < 2 / c + 1 by positivity))
    rw [lt_div_iff₀ (by positivity)] at hε'
    have hHc : ∀ h ∈ w, IsCircleMap h := fun h hh => by
      have h1 : h ∈ L.map Prod.snd := hL ▸ List.mem_flatMap.2 ⟨h, hh, by simp⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h1
      exact (H.hole q hq).2
    have hL₁ := isSquareTimes_one_pairs hHc
    have hL₀ := isSquareTimes_one_pairs (w := [h]) (by simpa using (H₀.hole _ List.mem_cons_self).2)
    rw [← hL] at hL₁
    obtain ⟨Y, H', j', k'', hLt', h'⟩ := hk'.exists_insertion hK hB hR hJ hF hp hz ha hb
      (by simpa [Function.comp_def] using hL₁) (by simpa using hL₀) h₀ hg hLt (by simpa using ht)
      (by simpa using hwh) (by linarith [show 2 * (ε' / c) + ε' = ε' * (2 / c + 1) by ring])
    refine ⟨_, H', Y, j', k'', _, _, ?_, hLt', h'⟩
    rw [List.map_append, map_snd_insertedHoles, hL]
    simp

/-- Copies of the surface in an earlier slice may be put into the last one, if they pass the holes
between them. -/
theorem SurfaceNeck.IsLateSlice.number_eq {H : IsStack a b L} {X : TwistedSpace}
    {j : (H.cylinder hf).piece → X.toPiece} {k : K.piece → (X.relabel swapSigns).toPiece}
    (h : K.IsLateSlice J hf v H j k s ε) (hJ : IsCircleProduct J) {z : N → ℂ}
    (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hL : L.Pairwise fun h h' => h.1 ≠ h'.1)
    {α β : ℝ} (hαβ : α < β) (hβ : β ≤ s - ε)
    (hp : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (hLz : ∀ h ∈ L, β ≤ h.1 → H.IsPassed hf h.1 h.2 z) (m : ℕ) :
    number X ((((H.cylinder hf).slab hαβ hp).map h.isIn.isPart).places 0 (List.replicate m
      ⟨_, ((H.cylinder hf).isAngle_slab hαβ hp (hJ.isCircleMap hz)).map h.isIn.isPart⟩)) =
      number (X.relabel swapSigns) (K.places h.isIn_neck.isPart m) := by
  have h1 : s - ε < s + ε := by linarith [h.pos]
  have h2 : ∀ t ∈ Ioo (s - ε) (s + ε), ∀ y, (t, y) ∈ (H.cylinder hf).part := fun t ht y =>
    H.mem_part_of_forall hf (by constructor <;> linarith [ht.1, ht.2, h.nonneg, h.pos, h.add_le])
      fun q hq _ => ((h.hole_le q hq).trans_lt ht.1).ne'
  have h3 := H.places_eq_of_isPassed isInvariant_number vanishesOnTori_number h.isConnected h.isIn
    hL hαβ hβ h1 hp h2 (w := List.replicate m ⟨z, hJ.isCircleMap hz⟩) (fun q hq ht E hE => by
      obtain rfl := List.eq_of_mem_replicate hE
      exact hLz q hq ht.1) (k := 0) (l := []) .nil (by simp [Slab.IsFree]) (by simp [Slab.IsFree])
      (by simp)
  rw [List.append_nil, List.append_nil, List.map_replicate, List.map_replicate] at h3
  exact h3.trans (h.isPolar.number_eq hJ hz h.isIn.isPart h.isIn_neck.isPart h.isConnected h.pos h1
    h2 m).symm

end Step

end FurtherProofs.PropertyP
