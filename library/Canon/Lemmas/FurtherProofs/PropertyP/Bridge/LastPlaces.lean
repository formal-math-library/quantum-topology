/-
The last insertions before the holes of a cylinder, moved to other places.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Germ
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Seam
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# The last insertions

The numbers of a twisted space which contains a cylinder with holes do not change when the last
insertions before the holes are moved to other fibres of a map to the plane.  So they can be moved
into the neck around the first hole, and into a cut cylinder in the cylinder over a double.

## Main results

* `FurtherProofs.PropertyP.IsStack.number_append_replicate`
* `FurtherProofs.PropertyP.IsStack.number_neck`
* `FurtherProofs.PropertyP.IsFold.number_cutPlace`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

theorem Slab.places_append {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X} (k : ℕ)
    (w w' : List S.angles) :
    S.places k (w ++ w') = S.places k w ++ S.places (k + w.length) w' := by
  induction w generalizing k with
  | nil => rfl
  | cons E w ih =>
    rw [List.length_cons, add_comm w.length, ← add_assoc]
    exact congrArg _ (ih (k + 1))

theorem Slab.zeros_subset_of_mem_places {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}
    {S : Slab X} {k : ℕ} {w : List S.angles} {p : Place X} (hp : p ∈ S.places k w) :
    p.zeros ⊆ S.region := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  exact (time_eq_of_mem_zeros_places hi hx).1

section Stack

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b : N → ℂ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} (H : IsStack a b L)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)

/-- **The last insertions before the holes are moved** to other places. -/
theorem IsStack.number_append_replicate {n : Counting} (hn : IsInvariant n) {v : N → ℍ[ℝ]}
    {X : TwistedSpace} (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece}
    (hj : (H.cylinder hf).IsIn v X j) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) {c : X.toPiece → ℂ} {V : Set X.toPiece} {D : Set ℂ}
    (hc : IsPlaneMap c V D) {P : List (Place X.toPiece)} (hP : IsSeparated P)
    (hPj : ∀ p ∈ P, p.zeros ⊆ range j \ ((H.slab hf).map hj.isPart).region)
    {E : {E : N → ℂ // IsCircleMap E}}
    (h : ∀ k, ∀ p ∈ ((H.slab hf).map hj.isPart).places k
      ((List.replicate P.length E).map (H.angle hf hj)), ∀ p' ∈ P,
        ∃ z z', segment ℝ z z' ⊆ D ∧ p.IsPoint c V z ∧ p'.IsPoint c V z')
    (w : List {E : N → ℂ // IsCircleMap E}) :
    H.number hf n hj l (w ++ List.replicate P.length E) =
      n X (P ++ (((H.slab hf).map hj.isPart).places 0 (w.map (H.angle hf hj)) ++ l)) := by
  set S := (H.slab hf).map hj.isPart
  set A := S.places 0 (w.map (H.angle hf hj))
  set B := S.places (0 + (w.map (H.angle hf hj)).length)
    ((List.replicate P.length E).map (H.angle hf hj))
  have h0 : ∀ k w', IsSeparated (S.places k w' ++ l) := fun k w' =>
    Slab.isSeparated_places hl fun p hp x hx hxS =>
      (disjoint_left.1 (hlj p hp) hx (image_subset_range _ _ hxS)).elim
  have h1 : H.number hf n hj l (w ++ List.replicate P.length E) = n X (A ++ B ++ l) := by
    rw [number, List.map_append, Slab.places_append]
  have h2 : IsSeparated (A ++ B ++ l) := by
    rw [← Slab.places_append]
    exact h0 _ _
  have h3 : (A ++ B ++ l).Perm (B ++ (A ++ l)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right l
  have hA : ∀ p ∈ A, p.zeros ⊆ S.region := fun p hp => Slab.zeros_subset_of_mem_places hp
  have hB : ∀ p ∈ B, p.zeros ⊆ S.region := fun p hp => Slab.zeros_subset_of_mem_places hp
  rw [h1, hn.perm hX h2 h3]
  refine hn.eq_of_forall₂_isPoint hX hc (List.forall₂_iff_zip.2 ⟨?_, fun hp => ?_⟩)
    ((h3.pairwise_iff fun h => h.symm).1 h2) (List.pairwise_append.2 ⟨hP, h0 _ _, ?_⟩) ?_
  · simp [B, Slab.length_places]
  · exact h _ _ (List.of_mem_zip hp).1 _ (List.of_mem_zip hp).2
  · intro p hp p' hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact disjoint_left.2 fun x hx hx' => (hPj p hp hx).2 (hA p' hp' hx')
    · exact (hlj p' hp').symm.mono_left fun x hx => (hPj p hp hx).1
  · exact fun p hp p' hp' => disjoint_left.2 fun x hx hx' => (hPj p' hp' hx').2 (hB p hp hx)

/-- The last map may be turned. -/
theorem IsStack.number_append_replicate_congr {n : Counting} (hn : IsInvariant n) {v : N → ℍ[ℝ]}
    {X : TwistedSpace} (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece}
    (hj : (H.cylinder hf).IsIn v X j) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlj : ∀ p ∈ l, Disjoint p.zeros (range j)) (w : List {E : N → ℂ // IsCircleMap E}) (m : ℕ)
    {E F : {E : N → ℂ // IsCircleMap E}} {t : ℝ}
    (h : ∀ y, F.1 y = E.1 y * Complex.exp (t * Complex.I)) :
    H.number hf n hj l (w ++ List.replicate m E) = H.number hf n hj l (w ++ List.replicate m F) :=
  H.number_congr hf hn hX hj hl hlj (List.rel_append (List.forall₂_same.2 fun E _ =>
    ⟨0, contMDiff_const, by simp⟩) (List.forall₂_iff_get.2 ⟨by simp, fun i _ _ => by
      simpa using ⟨fun _ => t, contMDiff_const, h⟩⟩))

/-- A cylinder has no hole at a point where none of the maps is `1` at this time. -/
theorem IsStack.mem_part_of_forall {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) {y : N}
    (h : ∀ h ∈ L, h.2 y = 1 → t ≠ h.1) : (t, y) ∈ (H.cylinder hf).part := by
  refine ⟨⟨ht, trivial⟩, fun h0 => ?_⟩
  obtain ⟨i, hi, h0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  have h1 : t = i.1 := eq_of_hole_eq_zero ((H.hole i hi).2.norm_eq_one y) h0
  refine h i hi ?_ h1
  simp only [h1] at h0
  linear_combination -h0

end Stack

section Collar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {E : N → ℂ}
  {ρ : ℝ}

/-- The angle of a map to the circle is smooth where it is less than `π`. -/
theorem IsCircleMap.contMDiffOn_arg (hE : IsCircleMap E) (hρ : ρ ≤ Real.pi) :
    IsOpen {y | |(E y).arg| < ρ} ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ) ∞ (fun y => (E y).arg) {y | |(E y).arg| < ρ} := by
  have h1 : ∀ y, |(E y).arg| < ρ → ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => (E y).arg) y := fun y hy => by
    have h2 : E y ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨fun h => by
      rw [h, abs_of_pos Real.pi_pos] at hy
      exact hy.not_ge hρ, norm_ne_zero_iff.1 (by simp [hE.norm_eq_one])⟩
    exact (Manifold.contDiffAt_arg h2).contMDiffAt.comp y (hE.contMDiff y)
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy => ?_, fun y hy => (h1 y hy).contMDiffWithinAt⟩
  exact (h1 y hy).continuousAt.abs.eventually_lt_const hy

/-- The points of a compact three-manifold whose angles form a compact set. -/
theorem IsCircleMap.isCompact_arg [CompactSpace N] (hE : IsCircleMap E) (hρ : ρ ≤ Real.pi)
    {K : Set ℝ} (hK : K ⊆ Ioo (-ρ) ρ) (hK' : IsCompact K) :
    IsCompact {y | |(E y).arg| < ρ ∧ (E y).arg ∈ K} := by
  have h1 : {y | |(E y).arg| < ρ ∧ (E y).arg ∈ K} =
      E ⁻¹' ((fun t : ℝ => Complex.exp (t * Complex.I)) '' K) := by
    ext y
    constructor
    · rintro ⟨-, h1⟩
      refine ⟨_, h1, ?_⟩
      simpa [hE.norm_eq_one] using Complex.norm_mul_exp_arg_mul_I (E y)
    · rintro ⟨t, ht, h1⟩
      have h2 : (E y).arg = t := by
        rw [← h1, Complex.arg_exp_mul_I, toIocMod_eq_self]
        constructor <;> linarith [(hK ht).1, (hK ht).2]
      rw [mem_ofPred_eq, h2]
      exact ⟨abs_lt.2 (hK ht), ht⟩
  rw [h1]
  have h2 : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
  exact ((hK'.image h2).isClosed.preimage hE.contMDiff.continuous).isCompact

/-- A collar does not run around the circle. -/
theorem IsCollar.le_pi {S : Type} [TopologicalSpace S] [Nonempty S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N} (hJ : IsCollar E J ρ) :
    ρ ≤ Real.pi := by
  by_contra! h
  obtain ⟨s⟩ := ‹Nonempty S›
  have hπ := Real.pi_pos
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min h (show Real.pi < 3 * Real.pi by linarith))
  obtain ⟨h1, h2⟩ := lt_min_iff.1 ht'
  have h3 : (E (J (s, t))).arg = t - 2 * Real.pi := by
    have h4 : Complex.exp (t * Complex.I) = Complex.exp ((t - 2 * Real.pi : ℝ) * Complex.I) := by
      rw [← Complex.exp_periodic.sub_eq]
      congr 1
      push_cast
      ring
    rw [hJ.apply_eq s t ⟨by linarith, h1⟩, h4, Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith
  obtain ⟨s', hs'⟩ := hJ.exists_eq (J (s, t)) (by
    rw [h3, abs_lt]
    constructor <;> linarith)
  rw [h3] at hs'
  have h4 := congrArg Prod.snd (hJ.injOn ⟨trivial, by linarith, by linarith⟩
    ⟨trivial, by linarith, h1⟩ hs')
  simp at h4

end Collar

/-- The image of a place is a point of a map to the plane. -/
theorem Place.isPoint_map {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q} {p : Place Y}
    {g : Y → X} (hg : Piece.IsPart g) {c : X → ℂ} {V : Set X} {z : ℂ} {Q : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ}
    (h0 : Q z = 0) (hQ : HasFDerivAt Q L z) (hL : 0 < (conj (L 1) * L Complex.I).im)
    (h1 : ∀ x ∈ p.zeros, g x ∈ V ∧ c (g x) = z ∧ ∀ᶠ x in 𝓝 x, p.toFun x = Q (c (g x)))
    (h2 : ∀ y ∈ V, c y = z → ∃ x ∈ p.zeros, g x = y) : (p.map hg).IsPoint c V z := by
  have h3 : ∀ x, (p.map hg).toFun (g x) = p.toFun x := fun x => hg.injective.extend_apply _ _ x
  have h4 : ∀ y ∈ (p.map hg).zeros, ∃ x ∈ p.zeros, g x = y := by
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    exact ⟨x, ⟨hx, (h3 x).symm.trans h⟩, rfl⟩
  refine ⟨Subset.antisymm (fun y hy => ?_) fun y hy => ?_, Q, L, h0, hQ, hL, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := h4 y hy
    exact ⟨(h1 x hx).1, (h1 x hx).2.1⟩
  · obtain ⟨x, hx, rfl⟩ := h2 y hy.1 hy.2
    exact ⟨⟨x, hx.1, rfl⟩, (h3 x).trans hx.2⟩
  · obtain ⟨x, hx, rfl⟩ := h4 y hy
    rw [← hg.isOpenEmbedding.map_nhds_eq x, eventually_map]
    filter_upwards [(h1 x hx).2.2] with x' h5
    rw [h3, h5]

/-- A segment of the imaginary line. -/
theorem segment_mul_I_subset {t t' : ℝ} {D : Set ℂ}
    (h : ∀ s ∈ uIcc t t', (s : ℂ) * Complex.I ∈ D) :
    segment ℝ ((t : ℂ) * Complex.I) (t' * Complex.I) ⊆ D := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  have h1 := h (a * t + b * t') (by
    rw [← segment_eq_uIcc]
    exact ⟨a, b, ha, hb, hab, rfl⟩)
  convert h1 using 1
  push_cast
  simp only [Complex.real_smul]
  ring

section Neck

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
  [ConnectedSpace S] {a b E : N → ℂ} {c : ℝ} {L : List (ℝ × (N → ℂ))}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {J : S × ℝ → N} {ρ : ℝ} {v : N → ℍ[ℝ]}
  (H : IsStack a b ((c, E) :: L)) (hL : ∀ h ∈ L, c < h.1)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hJ : IsCollar E J ρ)
  (hb : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ) (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧
    (∀ s, ‖u s‖ = 1) ∧ Odd m ∧ circlePairing o u (fun s => b (J (s, 0))) = m)

include hL in
/-- **The last insertions are moved into the neck** around the first hole. -/
theorem IsStack.number_neck {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {k : (hJ.neck hf H.left H.right hb).piece → (H.cylinder hf).piece} {ε : ℝ} (hε : 0 < ε)
    (hερ : ε * Real.exp 1 < min c ρ) (hk : Piece.IsPart k)
    (hkb : ∀ x, (H.cylinder hf).base (k x) = (c + ε * ((hJ.neck hf H.left H.right hb).plane x).re,
      J (((hJ.neck hf H.left H.right hb).base x).2,
        ε * ((hJ.neck hf H.left H.right hb).plane x).im)))
    (w : List {E : N → ℂ // IsCircleMap E}) (m : ℕ) :
    H.number hf n hj l (w ++ List.replicate m ⟨E, (H.hole _ List.mem_cons_self).2⟩) =
      n X ((hJ.neck hf H.left H.right hb).places (hj.isPart.comp hk) m ++
        (((H.slab hf).map hj.isPart).places 0 (w.map (H.angle hf hj)) ++ l)) := by
  have hE : IsCircleMap E := (H.hole _ List.mem_cons_self).2
  obtain ⟨hW, hθ⟩ := hE.contMDiffOn_arg hJ.le_pi
  have hc₀ := HoledCylinder.isPlaneMap (C := H.cylinder hf) hW hθ
    fun K hK hK' => hE.isCompact_arg hJ.le_pi hK hK'
  have hc := hc₀.map hj.isPart
  have hE1 : ∀ y, (E y).arg = 0 → E y = 1 := fun y hy => by
    have h := Complex.norm_mul_exp_arg_mul_I (E y)
    rw [hy, hE.norm_eq_one] at h
    simpa using h.symm
  set P := (hJ.neck hf H.left H.right hb).places (hj.isPart.comp hk) m
  have hP : P.length = m := by simp [P, SurfaceNeck.places, Slab.length_places]
  let F : {E : N → ℂ // IsCircleMap E} := ⟨fun y => E y * Complex.exp (Real.pi * Complex.I),
    hE.mul (IsCircleMap.exp (f := fun _ => Real.pi) contMDiff_const)⟩
  have hF : ∀ x, F.1 ((H.cylinder hf).base x).2 = -E ((H.cylinder hf).base x).2 := fun x => by
    simp [F]
  have h1 := H.number_append_replicate_congr hf hn hX hj hl hlj w m (E := ⟨E, hE⟩) (F := F)
    fun y => rfl
  rw [h1, ← hP]
  set C : X.toPiece → ℂ := Function.extend j (fun x => (((E ((H.cylinder hf).base x).2).arg : ℂ) +
    ((H.cylinder hf).base x).1 * Complex.I)) 0
  set V : Set X.toPiece := j '' {x | ((H.cylinder hf).base x).2 ∈ {y | |(E y).arg| < ρ}}
  have hC : ∀ x, C (j x) = (E ((H.cylinder hf).base x).2).arg +
      ((H.cylinder hf).base x).1 * Complex.I := fun x => hj.isPart.injective.extend_apply _ _ x
  obtain ⟨hεc, hερ⟩ := lt_min_iff.1 hερ
  have hkt : ∀ x, ε * ((hJ.neck hf H.left H.right hb).plane x).im ∈ Ioo (-ρ) ρ := fun x => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      (SurfaceNeck.base_mem x).2.le) hε.le).trans_lt hερ
  have hkE : ∀ x, (E ((H.cylinder hf).base (k x)).2).arg =
      ε * ((hJ.neck hf H.left H.right hb).plane x).im := fun x => by
    rw [hkb]
    exact hJ.arg_apply hJ.le_pi _ (hkt x)
  have hPz : ∀ p ∈ P, ∃ t ∈ Ioo 0 c, p.IsPoint C V (t * Complex.I) := fun p hp => by
    suffices h : ∃ r ∈ Ioo (Real.exp (-1)) (Real.exp 1),
        p.IsPoint C V ((c + ε * (-r : ℝ)) * Complex.I) by
      obtain ⟨r, hr, h⟩ := h
      have h0 := (Real.exp_pos (-1)).trans hr.1
      refine ⟨c - ε * r, ⟨?_, by linarith [mul_pos hε h0]⟩, ?_⟩
      · linarith [mul_lt_mul_of_pos_left hr.2 hε]
      · push_cast at h ⊢
        rwa [sub_eq_add_neg, ← mul_neg]
    refine SurfaceNeck.exists_isPoint_of_mem_places (hj.isPart.comp hk)
      (κ := fun z => (c + ε * z) * Complex.I) (fun x => ?_) (fun z _ w _ hzw => by
        simpa [hε.ne'] using hzw) (fun r hr => exists_hasStrictFDerivAt
          ((((hasStrictDerivAt_id _).const_mul (ε : ℂ)).const_add (c : ℂ)).mul_const Complex.I)
            (by simp [hε.ne'])) ?_ hp
    · refine ⟨⟨k x, ?_, rfl⟩, ?_⟩
      · show |(E ((H.cylinder hf).base (k x)).2).arg| < ρ
        rw [hkE]
        exact abs_lt.2 (hkt x)
      · rw [Function.comp_apply, hC, hkE, hkb]
        apply Complex.ext <;> simp
    · rintro x _ ⟨y, hy, rfl⟩ h2
      rw [hC, Function.comp_apply, hC, hkE, hkb] at h2
      have h3 := congrArg Complex.re h2
      have h4 := congrArg Complex.im h2
      simp at h3 h4
      obtain ⟨s, hs⟩ := hJ.exists_eq _ hy
      obtain ⟨x', hx'⟩ : ((hJ.neck hf H.left H.right hb).plane x, s) ∈
          range (hJ.neck hf H.left H.right hb).base := by
        rw [SurfaceNeck.range_base]
        exact SurfaceNeck.base_mem x
      have h5 : (H.cylinder hf).base (k x') = (H.cylinder hf).base y := by
        rw [hkb, SurfaceNeck.plane, hx']
        exact Prod.ext h4.symm (by rw [← hs, h3])
      obtain ⟨g, rfl⟩ := HoledCylinder.base_eq_iff.1 h5
      exact ⟨g • x', congrArg j (hk.map_smul g x')⟩
  refine H.number_append_replicate hf hn hX hj hl hlj hc (SurfaceNeck.isSeparated_places _ m)
    (fun p hp x hx => ?_) (fun i p hp p' hp' => ?_) w
  · obtain ⟨t, ht, h2⟩ := hPz p hp
    rw [h2.zeros_eq] at hx
    obtain ⟨⟨x, hx, rfl⟩, h3⟩ := hx
    refine ⟨mem_range_self x, fun ⟨x', hx', h4⟩ => ?_⟩
    rw [hj.isPart.injective h4] at hx'
    rw [hC] at h3
    have h5 : ((H.cylinder hf).base x).1 = t := by simpa using congrArg Complex.im h3
    exact (ht.1.trans_eq h5.symm).not_gt hx'.2
  · obtain ⟨t, ht, h2⟩ := H.exists_isPoint_of_eventually hf hj F (κ := fun w => w * Complex.I)
      (c := C) (V := V) (fun t ht => exists_hasStrictFDerivAt
        ((hasStrictDerivAt_id _).mul_const Complex.I) (by simp)) (fun x hx hx1 => by
          rw [hF, neg_inj] at hx1
          refine ⟨⟨x, ?_, rfl⟩, .of_forall fun x => ?_⟩
          · show |(E ((H.cylinder hf).base x).2).arg| < ρ
            simpa [hx1] using hJ.pos
          · rw [hC, hF, neg_neg]
            linear_combination (E ((H.cylinder hf).base x).2).arg * Complex.I_sq)
      (by
        rintro _ ⟨x, hx, rfl⟩ t ht h3
        rw [hC] at h3
        have h4 := congrArg Complex.re h3
        have h5 := congrArg Complex.im h3
        simp at h4 h5
        refine ⟨x, h5, ?_, rfl⟩
        rw [hF, neg_inj]
        exact hE1 _ h4) hp
    obtain ⟨t', ht', h3⟩ := hPz p' hp'
    refine ⟨_, _, segment_mul_I_subset fun s hs => ⟨?_, fun y hy h4 => ?_⟩, h2, h3⟩
    · simpa using hJ.pos
    · have h5 : ((s : ℂ) * Complex.I).im = s := by simp
      rw [h5]
      rw [uIcc_of_le (ht.2.trans ht'.1).le] at hs
      refine H.mem_part_of_forall hf ⟨ht.1.trans_le hs.1, hs.2.trans_lt (ht'.2.trans
        (H.hole _ List.mem_cons_self).1.2)⟩ fun h hh _ h6 => ?_
      rcases List.mem_cons.1 hh with rfl | hh
      · exact (hs.2.trans_lt ht'.2).ne h6
      · exact (hs.2.trans_lt (ht'.2.trans (hL h hh))).ne h6

end Neck

section Cut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

omit [T2Space N] in
/-- The points of the upper sheet of a double whose angles form a compact set. -/
theorem IsFold.isCompact_arg (H : IsFold 3 E r) {K : Set ℝ} (hK : K ⊆ Ioo (-r) r)
    (hK' : IsCompact K) :
    IsCompact {y : H.Double | 0 < H.height y ∧ (-E (H.proj y)).arg ∈ K} := by
  have h1 : {y : H.Double | 0 < H.height y ∧ (-E (H.proj y)).arg ∈ K} =
      {y : H.Double | 0 ≤ H.height y ∧ (-E (H.proj y)).arg ∈ K} := by
    ext y
    refine ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨h.1.lt_of_ne fun h0 => ?_, h.2⟩⟩
    have h2 := H.height_sq y
    rw [← h0] at h2
    have h3 := sq_lt_sq' (hK h.2).1 (hK h.2).2
    linarith
  rw [h1]
  exact ((isClosed_le continuous_const H.regularZero.contMDiff_height.continuous).inter
    (hK'.isClosed.preimage H.contMDiff_arg.continuous)).isCompact

/-- **The last insertions are moved into the cut cylinder.** -/
theorem IsFold.number_cutPlace {n : Counting} (hn : IsInvariant n) (H : IsFold 3 E r)
    (H₀ : IsStack a b [(0, E)]) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {a' b' : H.Double → ℂ} {L : List (ℝ × (H.Double → ℂ))} (H' : IsStack a' b' L)
    {F : Fin 3 → (y : H.Double) → TangentSpace (𝓡 3) y}
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ) {δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    {m : (H₀.cutCylinder hf δ).piece → (H'.cylinder hF).piece} (hm : Piece.IsPart m) {ε η t : ℝ}
    (hε : 0 < ε) (hεt : ε < t) (hη : 0 < η)
    (hmb : ∀ x, |CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi| < η →
      ((H'.cylinder hF).base (m x)).1 = ε * ((H₀.cutCylinder hf δ).base x).1 + t ∧
      H.proj ((H'.cylinder hF).base (m x)).2 =
        CyclicCover.proj ((H₀.cutCylinder hf δ).base x).2 ∧
      0 < H.height ((H'.cylinder hF).base (m x)).2)
    (hL : ∀ h ∈ L, ∀ y, 0 < H.height y → |Complex.arg (-E (H.proj y))| < η → h.2 y = 1 → t < h.1)
    {v : H.Double → ℍ[ℝ]} {X : TwistedSpace} (hX : X.IsConnected)
    {j : (H'.cylinder hF).piece → X.toPiece} (hj : (H'.cylinder hF).IsIn v X j)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    {τ : ℝ} (hτ : IsCircleMap (H.seam τ)) (w : List {E : H.Double → ℂ // IsCircleMap E}) (k : ℕ) :
    H'.number hF n hj l (w ++ List.replicate k ⟨H.seam τ, hτ⟩) =
      n X ((List.range k).map (fun i => (H₀.cutPlace hf δ (t := slotTime i - 1)
        ⟨by linarith [(slotTime_mem i).1], by linarith [(slotTime_mem i).2]⟩ hδ).map
          (hj.isPart.comp hm)) ++ (((H'.slab hF).map hj.isPart).places 0 (w.map (H'.angle hF hj)) ++
            l)) := by
  have hc := (HoledCylinder.isPlaneMap (C := H'.cylinder hF) (W := {y : H.Double | 0 < H.height y})
    (isOpen_lt continuous_const H.regularZero.contMDiff_height.continuous)
      H.contMDiff_arg.contMDiffOn fun K hK hK' => H.isCompact_arg hK hK').map hj.isPart
  set C : X.toPiece → ℂ := Function.extend j (fun x =>
    ((-E (H.proj ((H'.cylinder hF).base x).2)).arg : ℂ) +
      ((H'.cylinder hF).base x).1 * Complex.I) 0
  set V : Set X.toPiece := j '' {x | ((H'.cylinder hF).base x).2 ∈ {y : H.Double | 0 < H.height y}}
  have hC : ∀ x, C (j x) = (-E (H.proj ((H'.cylinder hF).base x).2)).arg +
      ((H'.cylinder hF).base x).1 * Complex.I := fun x => hj.isPart.injective.extend_apply _ _ x
  have hE1 : ∀ y : H.Double, (-E (H.proj y)).arg = 0 → E (H.proj y) = -1 := fun y hy => by
    have h := Complex.norm_mul_exp_arg_mul_I (-E (H.proj y))
    rw [hy, norm_neg, H.norm_eq_one] at h
    rw [← neg_eq_iff_eq_neg]
    simpa using h.symm
  have hsin : ∀ y : H.Double, r * Real.sin (H.angle y).arg = (-E (H.proj y)).arg := fun y => by
    rw [Complex.sin_arg, H.norm_angle, div_one]
    exact mul_div_cancel₀ _ H.mem_Ioo.1.ne'
  -- the fibre in the upper sheet
  have hx₀ : ∀ s ∈ Ioo (-1 : ℝ) 0, ∀ y : H.Double, 0 < H.height y → (-E (H.proj y)).arg = 0 →
      ∃ x, CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 = Real.pi ∧
        ((H₀.cutCylinder hf δ).base x).1 = s ∧ (H'.cylinder hF).base (m x) = (ε * s + t, y) :=
    fun s hs y hy hy0 => by
      obtain ⟨p, hp, hpπ⟩ : ∃ p : H₀.Cut, p.proj = H.proj y ∧ p.height = Real.pi :=
        ⟨.mk (H.proj y) Real.pi ((hE1 y hy0).trans Complex.exp_pi_mul_I.symm), rfl, rfl⟩
      obtain ⟨x, hx⟩ : (s, p) ∈ range (H₀.cutCylinder hf δ).base := by
        rw [HoledCylinder.range_base]
        exact H₀.mem_part_cutCylinder hf δ hs
          ⟨by linarith [hδ.1, Real.pi_pos], by linarith [hδ.2]⟩
      have h1 : CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 = Real.pi := by
        rw [hx]
        exact hpπ
      have h2 : ((H₀.cutCylinder hf δ).base x).1 = s := by rw [hx]
      obtain ⟨h3, h4, h5⟩ := hmb x (by rwa [h1, sub_self, abs_zero])
      rw [h2] at h3
      refine ⟨x, h1, h2, Prod.ext h3 (H.regularZero.injOn_proj_upperSheet h5 hy (h4.trans ?_))⟩
      rw [hx]
      exact hp
  have harg : ∀ p : H₀.Cut, |p.height - Real.pi| < Real.pi → (-E p.proj).arg = p.height - Real.pi :=
    fun p hp => by
      have h1 : Complex.exp (p.height * Complex.I) = E p.proj := CyclicCover.exp_height p
      have h2 : -E p.proj = Complex.exp ((p.height - Real.pi : ℝ) * Complex.I) := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub_pi_mul_I, h1]
      rw [h2, Complex.arg_exp_mul_I, toIocMod_eq_self]
      have := abs_lt.1 hp
      constructor <;> linarith
  have harg' : ∀ x, |CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi| < Real.pi →
      (-E (CyclicCover.proj ((H₀.cutCylinder hf δ).base x).2)).arg =
        CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi := fun x => harg _
  have hz : ∀ s (hs : s ∈ Ioo (-1 : ℝ) 0), ∀ x, x ∈ (H₀.cutPlace hf δ hs hδ).zeros ↔
      CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 = Real.pi ∧
        ((H₀.cutCylinder hf δ).base x).1 = s := fun s hs x => by
    rw [(H₀.isPoint_cutPlace hf hs hδ).zeros_eq, mem_ofPred_eq, Complex.ext_iff,
      IsStack.cutPlane_re, IsStack.cutPlane_im]
    simp
  have hP : ∀ s (hs : s ∈ Ioo (-1 : ℝ) 0), ((H₀.cutPlace hf δ hs hδ).map
      (hj.isPart.comp hm)).IsPoint C V ((ε * s + t : ℝ) * Complex.I) := fun s hs => by
    let A : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM +
      (Complex.ofRealCLM.comp (ε⁻¹ • Complex.imCLM)).smulRight Complex.I
    have hA : ∀ w, A w = w.re + (ε⁻¹ * w.im : ℝ) * Complex.I := fun w => by simp [A]
    refine Place.isPoint_map (hj.isPart.comp hm)
      (Q := fun w => A w - (ε⁻¹ * t + s : ℝ) * Complex.I) ?_ (A.hasFDerivAt.sub_const _) ?_
        (fun x hx => ?_) fun y hy hyz => ?_
    · rw [hA]
      apply Complex.ext
      · simp
      · simp
        field_simp
        ring
    · rw [hA, hA]
      simpa using hε
    · obtain ⟨h1, h2⟩ := (hz s hs x).1 hx
      obtain ⟨h3, h4, h5⟩ := hmb x (by rwa [h1, sub_self, abs_zero])
      refine ⟨⟨m x, h5, rfl⟩, ?_, ?_⟩
      · have h6 := harg' x (by rw [h1, sub_self, abs_zero]; exact Real.pi_pos)
        rw [Function.comp_apply, hC, h3, h4, h2, h6, h1]
        simp
      · have h6 : ContinuousAt
            (fun x => |CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi|) x :=
          ((CyclicCover.continuous_height.comp (continuous_snd.comp
            HoledCylinder.contMDiff_base.continuous)).sub continuous_const).abs.continuousAt
        have h7 : |CyclicCover.height ((H₀.cutCylinder hf δ).base x).2 - Real.pi| <
            min η Real.pi := by
          rw [h1, sub_self, abs_zero]
          exact lt_min hη Real.pi_pos
        filter_upwards [h6.eventually_lt_const h7] with x' h7
        obtain ⟨h7, h8⟩ := lt_min_iff.1 h7
        obtain ⟨h9, h10, -⟩ := hmb x' h7
        rw [Function.comp_apply, hC, h9, h10, harg' x' h8, hA]
        apply Complex.ext
        · simp [IsStack.cutPlace]
        · simp [IsStack.cutPlace]
          field_simp
          ring
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hC] at hyz
      have h1 := congrArg Complex.re hyz
      have h2 := congrArg Complex.im hyz
      simp at h1 h2
      obtain ⟨x₀, h3, h4, h5⟩ := hx₀ s hs _ hx h1
      obtain ⟨g, rfl⟩ := HoledCylinder.base_eq_iff.1 (h5.trans (Prod.ext h2.symm rfl))
      refine ⟨g • x₀, (hz s hs _).2 ?_, congrArg j (hm.map_smul g x₀)⟩
      rw [HoledCylinder.base_smul]
      exact ⟨h3, h4⟩
  let G : {E : H.Double → ℂ // IsCircleMap E} := ⟨fun y => H.seam τ y *
    Complex.exp ((τ - Real.pi : ℝ) * Complex.I),
      hτ.mul (IsCircleMap.exp (f := fun _ => τ - Real.pi) contMDiff_const)⟩
  have hG : ∀ x, G.1 ((H'.cylinder hF).base x).2 = -H.angle ((H'.cylinder hF).base x).2 :=
    fun x => by
      have h1 : Complex.exp (-τ * Complex.I) * Complex.exp ((τ - Real.pi : ℝ) * Complex.I) =
          -1 := by
        rw [← Complex.exp_add, ← Complex.exp_neg_pi_mul_I]
        congr 1
        push_cast
        ring
      show Complex.exp (-τ * Complex.I) * H.angle _ *
        Complex.exp ((τ - Real.pi : ℝ) * Complex.I) = _
      linear_combination H.angle ((H'.cylinder hF).base x).2 * h1
  rw [H'.number_append_replicate_congr hF hn hX hj hl hlj w k (E := ⟨H.seam τ, hτ⟩) (F := G)
    fun y => rfl]
  have hs : ∀ i, slotTime i - 1 ∈ Ioo (-1 : ℝ) 0 := fun i =>
    ⟨by linarith [(slotTime_mem i).1], by linarith [(slotTime_mem i).2]⟩
  set P : List (Place X.toPiece) := (List.range k).map fun i =>
    (H₀.cutPlace hf δ (hs i) hδ).map (hj.isPart.comp hm)
  have hPk : P.length = k := by simp [P]
  rw [← hPk]
  refine H'.number_append_replicate hF hn hX hj hl hlj hc ?_
    (List.forall_mem_map.2 fun i _ x hx => ?_)
      (fun i p hp => List.forall_mem_map.2 fun i' _ => ?_) w
  · refine List.pairwise_map.2 (List.pairwise_lt_range.imp fun h1 =>
      (hP _ (hs _)).disjoint (hP _ (hs _)) fun h2 => (slotTime_lt h1).ne ?_)
    simpa [hε.ne'] using h2
  · rw [(hP _ (hs i)).zeros_eq] at hx
    obtain ⟨⟨x, hx, rfl⟩, h3⟩ := hx
    refine ⟨mem_range_self x, fun ⟨x', hx', h4⟩ => ?_⟩
    rw [hj.isPart.injective h4] at hx'
    rw [hC] at h3
    have h5 : ((H'.cylinder hF).base x).1 = ε * (slotTime i - 1) + t := by
      simpa using congrArg Complex.im h3
    have h6 : ((H'.cylinder hF).base x).1 < 0 := hx'.2
    nlinarith [(hs i).1]
  · have h1 : ∀ y : H.Double, 0 < H.height y → (-E (H.proj y)).arg = 0 → H.angle y = 1 :=
      fun y hy hy0 => by
        have h2 := H.height_sq y
        rw [hy0, zero_pow two_ne_zero, sub_zero, sq_eq_sq₀ hy.le H.mem_Ioo.1.le] at h2
        apply Complex.ext
        · simp [IsFold.angle, h2, H.mem_Ioo.1.ne']
        · simp [IsFold.angle, hy0]
    have hκ : ∀ s : ℝ, -((r * Real.sin (s : ℂ).im : ℝ) : ℂ) + (s : ℂ).re * Complex.I =
        s * Complex.I := fun s => by simp
    obtain ⟨s, hs', h2⟩ := H'.exists_isPoint_of_eventually hF hj G
      (κ := fun w => -(r * Real.sin w.im : ℝ) + w.re * Complex.I) (c := C) (V := V)
      (fun s _ => ⟨_, (Complex.ofRealCLM.hasStrictFDerivAt.comp _
        (((Real.hasStrictDerivAt_sin _).comp_hasStrictFDerivAt _
          Complex.imCLM.hasStrictFDerivAt).const_mul r)).neg.add
            ((Complex.ofRealCLM.comp Complex.reCLM).hasStrictFDerivAt.mul_const Complex.I), by
              simpa using H.mem_Ioo.1⟩)
      (fun x hx hx1 => by
        rw [hG, neg_inj] at hx1
        have h3 : H.height ((H'.cylinder hF).base x).2 / r = 1 := congrArg Complex.re hx1
        refine ⟨⟨x, ?_, rfl⟩, .of_forall fun x => ?_⟩
        · show 0 < H.height ((H'.cylinder hF).base x).2
          rw [(div_eq_one_iff_eq H.mem_Ioo.1.ne').1 h3]
          exact H.mem_Ioo.1
        · have h4 : (-E (H.proj ((H'.cylinder hF).base x).2)).arg =
              r * Real.sin (H.angle ((H'.cylinder hF).base x).2).arg := (hsin _).symm
          rw [hC, hG, neg_neg, h4]
          apply Complex.ext <;> simp)
      (by
        rintro _ ⟨x, hx, rfl⟩ s hs h3
        rw [hκ, hC] at h3
        have h4 : (-E (H.proj ((H'.cylinder hF).base x).2)).arg = 0 := by
          simpa using congrArg Complex.re h3
        have h5 : ((H'.cylinder hF).base x).1 = s := by simpa using congrArg Complex.im h3
        refine ⟨x, h5, ?_, rfl⟩
        rw [hG, neg_inj]
        exact h1 _ hx h4) hp
    rw [hκ] at h2
    have h3 : 0 < ε * (slotTime i' - 1) + t := by nlinarith [(hs i').1]
    have h4 : ε * (slotTime i' - 1) + t < t := by nlinarith [(hs i').2]
    refine ⟨_, _, segment_mul_I_subset fun u hu => ⟨?_, fun y hy hy0 => ?_⟩, h2, hP _ (hs i')⟩
    · simpa using H.mem_Ioo.1
    · have h5 : ((u : ℂ) * Complex.I).im = u := by simp
      have h6 : (-E (H.proj y)).arg = 0 := by simpa using hy0
      rw [uIcc_of_le (hs'.2.trans h3).le] at hu
      obtain ⟨x, -, -, hx⟩ := hx₀ _ (hs i') y hy h6
      have h7 := (HoledCylinder.base_mem (m x)).1.1
      rw [hx] at h7
      rw [h5]
      refine H'.mem_part_of_forall hF ⟨hs'.1.trans_le hu.1, hu.2.trans_lt h7.2⟩
        fun h hh hy1 h8 => ?_
      have h9 := hL h hh y hy (by rwa [h6, abs_zero]) hy1
      linarith [hu.2]

end Cut

end FurtherProofs.PropertyP
