/-
A field crossing the faces of a trisection and raising heights on its pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.FaceFunctions
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing a field across the faces

Near the surface a field is to increase the last two face functions at the rate one, on the faces
to cross from the earlier piece into the later one, inside the pieces to increase their heights.
These conditions are convex, so local solutions give a global one, equal to a given field on a
given closed set away from the surface.

## Main definitions and results

* `HandleCalculus.Trisect.crossSign`: the sign of the crossing of each face.
* `HandleCalculus.Trisect.exists_field_of_heights`: the glued field.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The sign of the derivative of a face function along a field which crosses from the piece `0`
into the others and from `1` into `2`. -/
def crossSign : Fin 3 → ℝ := ![-1, 1, 1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two rates of face functions give the third. -/
theorem IsFaceFunctions.differential_zero {T : Fin 3 → Set M} {u : Fin 3 → M → ℝ}
    (hu : IsFaceFunctions T u) (y : M) (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y v =
      -(differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y v + differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y v) := by
  have hd := fun c => ((hu.contMDiff c y).mdifferentiableAt (by simp)).hasMFDerivAt
  have h : HasMFDerivAt (𝓡 4) 𝓘(ℝ, ℝ) (u 0) y
      (-(differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y + differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y)) := by
    rw [show u 0 = -(u 1 + u 2) from funext fun z => by
      simp only [Pi.neg_apply, Pi.add_apply]
      linarith [hu.sum_eq_zero z]]
    exact ((hd 1).add (hd 2)).neg
  rw [differential, h.mfderiv]
  rfl

omit [IsManifold (𝓡 4) ∞ M] in
/-- Where the last two face functions increase at the rate one all faces are crossed with their
signs. -/
theorem IsFaceFunctions.crossSign_mul_pos {T : Fin 3 → Set M} {u : Fin 3 → M → ℝ}
    (hu : IsFaceFunctions T u) {y : M} {v : EuclideanSpace ℝ (Fin 4)}
    (h1 : differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y v = 1)
    (h2 : differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y v = 1) (c : Fin 3) :
    0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y v := by
  fin_cases c <;> simp [crossSign, hu.differential_zero, h1, h2]

variable [T2Space M]

/-- A smooth function on an open set is increased near a point which is not critical by some
smooth field. -/
theorem exists_local_field_pos_of_contMDiffOn {H : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hH : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ H U) {x : M} (hx : x ∈ U)
    (hc : ¬IsCriticalPoint (𝓡 4) H x) [CompactSpace M] :
    ∃ N ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
      ∀ y ∈ N, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) H y (V y) := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 4) (n := ⊤)
    isClosed_singleton (singleton_subset_iff.2 hxK)
  set G : M → ℝ := fun y => χ y * H y
  have hG : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ G := contMDiff_of_tsupport fun y hy =>
    (χ.contMDiff y).mul (hH.contMDiffAt (hU.mem_nhds (hKU (closure_minimal
      (fun z (hz : G z ≠ 0) => by_contra fun hzK => hz (by simp [G, hχ0 z hzK])) hK.isClosed hy))))
  rw [nhdsSet_singleton] at hχ1
  have he : G =ᶠ[𝓝 x] H := hχ1.mono fun y hy => by simp [G, hy]
  obtain ⟨N, hN, V, hV, hpos⟩ := exists_local_field_pos hG
    fun h => hc ((isCriticalPoint_iff_of_eventuallyEq he).1 h)
  exact ⟨_, Filter.inter_mem hN he.eventuallyEq_nhds, V, hV.mono inter_subset_left,
    fun y hy => by rw [differential, ← hy.2.mfderiv_eq]; exact hpos y hy.1⟩

/-- A field crossing the faces of a trisection with the rates one near the surface, raising the
heights inside the pieces, and given on a closed set away from the surface. -/
theorem exists_field_of_heights [CompactSpace M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}
    (hT : IsTrisection g k T) {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u)
    {H : Fin 3 → M → ℝ} (hH : ∀ c, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ (H c) (interior (T c)))
    (hsurf : ∀ x ∈ ⋂ c, T c, ∃ N ∈ 𝓝 x, ∃ V : (y : M) → TangentSpace (𝓡 4) y,
      ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
      ∀ y ∈ N, differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y (V y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y (V y) = 1 ∧
        ∀ c, y ∈ interior (T c) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) y (V y))
    (hface : ∀ c, ∀ x ∈ T (c + 2) ∩ T c, x ∉ ⋂ d, T d → ∃ N ∈ 𝓝 x,
      ∃ V : (y : M) → TangentSpace (𝓡 4) y,
        ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 4) M)) N ∧
        ∀ y ∈ N, 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (V y) ∧
          ∀ d, y ∈ interior (T d) → 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H d) y (V y))
    {L O : Set M} (hLc : IsClosed L) (hO : IsOpen O) (hLO : L ⊆ O)
    (hLS : Disjoint L (⋂ c, T c)) {X₀ : (y : M) → TangentSpace (𝓡 4) y}
    (hX₀ : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun y => (⟨y, X₀ y⟩ : TangentBundle (𝓡 4) M)) O)
    (hX₀H : ∀ c, ∀ y ∈ O, y ∈ interior (T c) → ¬IsCriticalPoint (𝓡 4) (H c) y →
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) y (X₀ y))
    (hX₀F : ∀ c, ∀ y ∈ O, y ∈ T (c + 2) ∩ T c →
      0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (X₀ y))
    (hcrit : ∀ c, ∀ y ∈ interior (T c), IsCriticalPoint (𝓡 4) (H c) y → y ∈ L) :
    ∃ X : M → EuclideanSpace ℝ (Fin 4),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle (𝓡 4) M)) ∧
      EqOn X X₀ L ∧
      (∀ᶠ y in 𝓝ˢ (⋂ c, T c), differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y (X y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y (X y) = 1) ∧
      (∀ c, ∀ y ∈ T (c + 2) ∩ T c,
        0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y (X y)) ∧
      ∀ c, ∀ y ∈ interior (T c), ¬IsCriticalPoint (𝓡 4) (H c) y →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) y (X y) := by
  choose N hN V hV hVp using hsurf
  set G : Set M := (⋃ x, ⋃ hx, interior (N x hx)) ∩ Lᶜ with hG
  have hSG : (⋂ c, T c) ⊆ G := fun x hx => ⟨mem_iUnion₂.2 ⟨x, hx,
    mem_interior_iff_mem_nhds.2 (hN x hx)⟩, fun h => disjoint_left.1 hLS h hx⟩
  have hGo : IsOpen G :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior).inter hLc.isOpen_compl
  obtain ⟨C, hC, hSC, hCG⟩ := exists_compact_between
    (isClosed_iInter fun c => hT.isClosed_piece c).isCompact hGo hSG
  let t : (y : M) → Set (TangentSpace (𝓡 4) y) := fun y =>
    {v | (y ∈ C → differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y v = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y v = 1) ∧
      (y ∈ L → v = X₀ y) ∧
      (∀ c, y ∈ T (c + 2) ∩ T c → 0 < crossSign c * differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y v) ∧
      ∀ c, y ∈ interior (T c) → ¬IsCriticalPoint (𝓡 4) (H c) y →
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (H c) y v}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b ha hb hab
    have key : ∀ (F : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (r s : ℝ) (v w : EuclideanSpace ℝ (Fin 4)),
        F (r • v + s • w) = r * F v + s * F w := fun F r s v w => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine ⟨fun h => ⟨(key _ a b v w).trans ?_, (key _ a b v w).trans ?_⟩, fun h => ?_,
      fun c h => ?_, fun c h h' => lt_of_lt_of_eq
        (convex_Ioi (0 : ℝ) (hv.2.2.2 c h h') (hw.2.2.2 c h h') ha hb hab) (key _ a b v w).symm⟩
    · rw [(hv.1 h).1, (hw.1 h).1, mul_one, mul_one, hab]
    · rw [(hv.1 h).2, (hw.1 h).2, mul_one, mul_one, hab]
    · exact (congrArg₂ (fun p q : EuclideanSpace ℝ (Fin 4) => a • p + b • q) (hv.2.1 h)
        (hw.2.1 h)).trans (Convex.combo_self hab _)
    · refine lt_of_lt_of_eq
        (convex_Ioi (0 : ℝ) (hv.2.2.1 c h) (hw.2.2.1 c h) ha hb hab) ?_
      have h1 := key (differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) y) a b v w
      show a * _ + b * _ = crossSign c * _
      refine Eq.trans ?_ (congrArg (crossSign c * ·) h1).symm
      ring
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 4) (n := ⊤)
    (TangentSpace (𝓡 4) : M → Type _) t ht fun x₀ => by
    by_cases hxC : x₀ ∈ C
    · obtain ⟨hx, hxL⟩ := hCG hxC
      obtain ⟨x, hxS, hxN⟩ := mem_iUnion₂.1 hx
      refine ⟨interior (N x hxS) ∩ Lᶜ, (isOpen_interior.inter hLc.isOpen_compl).mem_nhds
        ⟨hxN, hxL⟩, V x hxS, (hV x hxS).mono fun y hy => interior_subset hy.1, fun y hy => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hVp x hxS y (interior_subset hy.1)
      exact ⟨fun _ => ⟨h1, h2⟩, fun h => absurd h hy.2,
        fun c _ => hu.crossSign_mul_pos h1 h2 c, fun c hc _ => h3 c hc⟩
    by_cases hxL : x₀ ∈ L
    · exact ⟨O ∩ Cᶜ, (hO.inter hC.isClosed.isOpen_compl).mem_nhds ⟨hLO hxL, hxC⟩, X₀,
        hX₀.mono inter_subset_left, fun y hy => ⟨fun h => absurd h hy.2, fun _ => rfl,
          fun c hc => hX₀F c y hy.1 hc, fun c hc hc' => hX₀H c y hy.1 hc hc'⟩⟩
    have hout : Cᶜ ∩ Lᶜ ∈ 𝓝 x₀ :=
      (hC.isClosed.isOpen_compl.inter hLc.isOpen_compl).mem_nhds ⟨hxC, hxL⟩
    by_cases hxF : ∃ c, x₀ ∈ T (c + 2) ∩ T c
    · obtain ⟨c, hc⟩ := hxF
      have hxS : x₀ ∉ ⋂ d, T d := fun h => hxC (interior_subset (hSC h))
      obtain ⟨W, hW, Y, hY, hYp⟩ := hface c x₀ hc hxS
      have hother : ∀ᶠ y in 𝓝 x₀, ∀ d, d ≠ c → y ∉ T (d + 2) ∩ T d := by
        refine eventually_all.2 fun d => ?_
        by_cases hdc : d = c
        · exact Eventually.of_forall fun y h => absurd hdc h
        refine (((hT.isClosed_piece _).inter (hT.isClosed_piece _)).isOpen_compl.eventually_mem
          fun hd => hxS (mem_iInter.2 fun j => ?_)).mono fun y hy _ => hy
        rcases (by decide : ∀ c d j : Fin 3, d ≠ c → j = c + 2 ∨ j = c ∨ j = d + 2 ∨ j = d)
          c d j hdc with rfl | rfl | rfl | rfl
        exacts [hc.1, hc.2, hd.1, hd.2]
      refine ⟨_, Filter.inter_mem hW (Filter.inter_mem hout hother), Y,
        hY.mono inter_subset_left, fun y hy => ⟨fun h => absurd h hy.2.1.1,
          fun h => absurd h hy.2.1.2, fun d hd => ?_, fun d hd _ => (hYp y hy.1).2 d hd⟩⟩
      obtain rfl : d = c := by_contra fun hdc => hy.2.2 d hdc hd
      exact (hYp y hy.1).1
    push Not at hxF
    obtain ⟨c, hc⟩ := mem_iUnion.1 (hT.iUnion_eq.ge (mem_univ x₀))
    have hint : x₀ ∈ interior (T c) := by
      by_contra hn
      have hfr : x₀ ∈ frontier (T c) := ⟨subset_closure hc, hn⟩
      rw [hT.frontier_piece c] at hfr
      have e : c + 1 + 2 = c := (by decide : ∀ d : Fin 3, d + 1 + 2 = d) c
      rcases hfr.2 with h | h
      · exact hxF (c + 1) ⟨e.symm ▸ hc, h⟩
      · exact hxF c ⟨h, hc⟩
    obtain ⟨W, hW, Y, hY, hYp⟩ := exists_local_field_pos_of_contMDiffOn isOpen_interior (hH c)
      hint fun h => hxL (hcrit c x₀ hint h)
    refine ⟨_, Filter.inter_mem hW (Filter.inter_mem hout (isOpen_interior.mem_nhds hint)), Y,
      hY.mono inter_subset_left, fun y hy => ⟨fun h => absurd h hy.2.1.1,
        fun h => absurd h hy.2.1.2, fun d hd => ?_, fun d hd _ => ?_⟩⟩
    · have : c ≠ d + 2 ∨ c ≠ d := (by decide : ∀ c d : Fin 3, c ≠ d + 2 ∨ c ≠ d) c d
      rcases this with h | h
      exacts [(disjoint_left.1 (hT.disjoint_interior h) hy.2.2 hd.1).elim,
        (disjoint_left.1 (hT.disjoint_interior h) hy.2.2 hd.2).elim]
    · obtain rfl : d = c := by_contra fun hdc => disjoint_left.1
        (hT.disjoint_interior (Ne.symm hdc)) hy.2.2 (interior_subset hd)
      exact hYp y hy.1
  refine ⟨fun y => s y, s.contMDiff, fun y hy => (hs y).2.1 hy, ?_, fun c y => (hs y).2.2.1 c,
    fun c y => (hs y).2.2.2 c⟩
  exact mem_nhdsSet_iff_forall.2 fun y hy =>
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hSC hy)) fun z hz => (hs z).1 hz

end HandleCalculus.Trisect

end
