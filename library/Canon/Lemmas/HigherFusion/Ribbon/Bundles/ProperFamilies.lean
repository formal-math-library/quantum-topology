import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Invariance
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LineFamily
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Proper families of manifolds with walls are fibre bundles

Let a family of manifolds with boundary and walls be locally a product over a set `B` of parameters
that is locally star-shaped, and let its part over every compact set be compact.  Then it is a fibre
bundle over `B` (Ehresmann).

## Main results

* `HigherFusion.FramedFamily.isFibreBundle_of_isCompact`
-/

open Set Filter Topology LineFamily
open scoped ContDiff

noncomputable section

namespace HigherFusion

/-- A set of parameters that is star-shaped near a point, up to the retraction to the parameters,
has near this point a contraction. -/
theorem ParameterSpace.exists_contraction {Q : ParameterSpace} {B : Set Q.Point} {b : Q.Point}
    (hB : ∀ᶠ b' in 𝓝[B] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ B) :
    ∃ O ∈ 𝓝 b, ∃ ρ : Q.Vec × ℝ → Q.Point, ContDiff ℝ ∞ (fun v => Q.vec (ρ v)) ∧
      ∀ b' ∈ O ∩ B, ρ (Q.vec b', 0) = b' ∧ ρ (Q.vec b', 1) = b ∧ ∀ t, ρ (Q.vec b', t) ∈ B := by
  obtain ⟨O, hO, hOB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
  refine ⟨O, hO, fun v => Q.retract (v.1 + Real.smoothTransition v.2 • (Q.vec b - v.1)),
    Q.contDiff_vec_retract.comp (contDiff_fst.add ((Real.smoothTransition.contDiff.comp
      contDiff_snd).smul (contDiff_const.sub contDiff_fst))), fun b' hb' => ⟨?_, ?_, fun t =>
        hOB hb' _ ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩⟩⟩
  · simp [Real.smoothTransition.zero, Q.retract_vec]
  · simp [Real.smoothTransition.one, Q.retract_vec]

namespace FramedFamily

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {Y : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Y →L[ℝ] ℝ}

variable (W B) in
/-- The vectors of the points of a family over the parameters in `B`. -/
def vectors : Set ((Fin W.dim → ℝ) × Q.Vec) := Q.toVec '' {w ∈ W.space | w.2 ∈ B}

variable (W B) in
/-- The vectors of the points of the walls over the parameters in `B`. -/
def wallVectors : Set ((Fin W.dim → ℝ) × Q.Vec) :=
  Q.toVec '' {w ∈ W.space | w.2 ∈ B ∧ w ∈ W.wall}

/-- The vectors of the family belong to its points. -/
theorem toVec_mem_vectors {w : Q.Points W.dim} :
    Q.toVec w ∈ W.vectors B ↔ w ∈ W.space ∧ w.2 ∈ B :=
  (Function.LeftInverse.injective Q.ofVec_toVec).mem_set_image

/-- The vectors of the walls belong to their points. -/
theorem toVec_mem_wallVectors {w : Q.Points W.dim} :
    Q.toVec w ∈ W.wallVectors B ↔ w ∈ W.space ∧ w.2 ∈ B ∧ w ∈ W.wall :=
  (Function.LeftInverse.injective Q.ofVec_toVec).mem_set_image

/-- The product structure near a point in terms of points with parameters. -/
theorem isProductAt_vectors {w : Q.Points W.dim} {s s' : Set ℝ}
    {φ : (Fin W.dim → ℝ) × Q.Vec → Y} {κ : Y × Q.Vec → Fin W.dim → ℝ}
    (hs : s ∈ ({univ, Ici 0, Iic 0, {0}} : Set (Set ℝ))) (hs' : s' ⊆ {0})
    (hφ : ∀ᶠ v in 𝓝 (Q.toVec w), ContDiffAt ℝ ∞ φ v)
    (hκ : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), ContDiffAt ℝ ∞ κ y)
    (hφκ : ∀ᶠ y in 𝓝 (φ (Q.toVec w), Q.vec w.2), φ (κ y, y.2) = y.1)
    (hS : ∀ᶠ z in 𝓝 w, z.2 ∈ B →
      (z ∈ W.space ↔ l (φ (Q.toVec z)) ∈ s ∧ κ (φ (Q.toVec z), Q.vec z.2) = z.1))
    (hH : ∀ᶠ z in 𝓝 w, z.2 ∈ B → z ∈ W.space → (z ∈ W.wall ↔ l (φ (Q.toVec z)) ∈ s')) :
    IsProductAt (W.vectors B) (W.wallVectors B) (Q.vec '' B) l (Q.toVec w) s s' φ κ where
  mem_models := hs
  subset_zero := hs'
  contDiffAt := hφ
  contDiffAt_symm := hκ
  left_inv := hφκ
  mem := by
    refine eventually_mem_image (p := fun v => l (φ v) ∈ s ∧ κ (φ v, v.2) = v.1) (hS.mono ?_)
    exact fun z hz => ⟨fun h => ⟨h.2, (hz h.2).1 h.1⟩, fun h => ⟨(hz h.1).2 h.2, h.1⟩⟩
  mem_part := by
    filter_upwards [ParameterSpace.eventually_nhds_toVec hH] with v hv
    rw [vectors, wallVectors, ParameterSpace.mem_image_toVec, ParameterSpace.mem_image_toVec,
      and_assoc]
    refine and_congr_right fun h => ?_
    rw [ParameterSpace.toVec_ofVec h] at hv
    exact ⟨fun h' => ⟨⟨h'.1, h'.2.1⟩, (hv h'.2.1 h'.1).1 h'.2.2⟩,
      fun h' => ⟨h'.1.1, h'.1.2, (hv h'.1.2 h'.1.1).2 h'.2⟩⟩

/-- The part of a family over the lines of a contraction `ρ` of the parameters in `B'`. -/
def overLines {N : ℕ} (B' : Set Q.Vec) (ρ : Q.Vec × ℝ → Q.Point) (T : Set ((Fin N → ℝ) × Q.Vec)) :
    Set ((Fin N → ℝ) × Q.Vec × ℝ) :=
  {z | z.2 ∈ B' ×ˢ univ ∧ (z.1, Q.vec (ρ z.2)) ∈ T}

/-- A family that is locally a product is locally a product over the lines of a contraction. -/
theorem isProductAt_overLines {O : Set Q.Point} {ρ : Q.Vec × ℝ → Q.Point}
    (hρ : ContDiff ℝ ∞ fun v => Q.vec (ρ v)) (hOB : ∀ b' ∈ O ∩ B, ∀ t, ρ (Q.vec b', t) ∈ B)
    {w : (Fin W.dim → ℝ) × Q.Vec × ℝ} {s s' : Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Y}
    {κ : Y × Q.Vec → Fin W.dim → ℝ} (h : IsProductAt (W.vectors B) (W.wallVectors B) (Q.vec '' B) l
      (Q.toVec (w.1, ρ w.2)) s s' φ κ) :
    IsProductAt (overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B))
      (overLines (Q.vec '' (O ∩ B)) ρ (W.wallVectors B)) ((Q.vec '' (O ∩ B)) ×ˢ univ) l w s s'
        (fun z => φ (z.1, Q.vec (ρ z.2))) fun y => κ (y.1, Q.vec (ρ y.2)) := by
  refine h.pull hρ ?_
  rintro ⟨_, t⟩ ⟨⟨b', hb', rfl⟩, -⟩
  exact ⟨_, hOB b' hb' t, rfl⟩

/-- A product structure over the lines of a contraction of the parameters near `b` to `b` is a
product structure near `b`. -/
theorem exists_product_of_overLines {b : Q.Point} (hb : b ∈ B) {O : Set Q.Point}
    {ρ : Q.Vec × ℝ → Q.Point} (hOB : ∀ b' ∈ O ∩ B,
      ρ (Q.vec b', 0) = b' ∧ ρ (Q.vec b', 1) = b ∧ ∀ t, ρ (Q.vec b', t) ∈ B)
    (h : HasIsomorphicEnds (overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B))
      (overLines (Q.vec '' (O ∩ B)) ρ (W.wallVectors B))) :
    ∃ τ σ : Q.Points W.dim → Fin W.dim → ℝ, Q.IsSmoothOn τ {w ∈ W.space | w.2 ∈ O ∩ B} ∧
      Q.IsSmoothOn σ {w | (w.1, b) ∈ W.space ∧ w.2 ∈ O ∩ B} ∧
        (∀ w ∈ W.space, w.2 ∈ O ∩ B → (τ w, b) ∈ W.space ∧ σ (τ w, w.2) = w.1 ∧
          ((τ w, b) ∈ W.wall ↔ w ∈ W.wall)) ∧
            ∀ w, (w.1, b) ∈ W.space → w.2 ∈ O ∩ B → (σ w, w.2) ∈ W.space ∧ τ (σ w, w.2) = w.1 := by
  obtain ⟨τ, σ, hτ, hσ, h1, h2⟩ := h
  have hs : ∀ {f : (Fin W.dim → ℝ) × Q.Vec → Fin W.dim → ℝ} {T T'}, ExtendsSmoothlyOn f T →
      (∀ w ∈ T', Q.toVec w ∈ T) → Q.IsSmoothOn (fun w => f (Q.toVec w)) T' := fun hf h =>
    ParameterSpace.isSmoothOn_iff.2 (hf.comp (.of_contDiff (Q.contDiff_toVec_ofVec W.dim) _)
      fun v hv => h _ hv)
  have h0' : ∀ w : Q.Points W.dim, w.2 ∈ O ∩ B → ∀ T,
      (w.1, Q.vec w.2, (0 : ℝ)) ∈ overLines (Q.vec '' (O ∩ B)) ρ T ↔ Q.toVec w ∈ T :=
    fun w hw T => by
      simp only [overLines, mem_ofPred_eq, (hOB _ hw).1]
      exact and_iff_right ⟨⟨_, hw, rfl⟩, trivial⟩
  have h1' : ∀ w : Q.Points W.dim, w.2 ∈ O ∩ B → ∀ T,
      (w.1, Q.vec w.2, (1 : ℝ)) ∈ overLines (Q.vec '' (O ∩ B)) ρ T ↔ Q.toVec (w.1, b) ∈ T :=
    fun w hw T => by
      simp only [overLines, mem_ofPred_eq, (hOB _ hw).2.1]
      exact and_iff_right ⟨⟨_, hw, rfl⟩, trivial⟩
  have h2' : ∀ w ∈ W.space, w.2 ∈ O ∩ B →
      (w.1, Q.vec w.2, (0 : ℝ)) ∈ overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B) :=
    fun w hw hwO => (h0' w hwO _).2 (toVec_mem_vectors.2 ⟨hw, hwO.2⟩)
  have h3' : ∀ w : Q.Points W.dim, (w.1, b) ∈ W.space → w.2 ∈ O ∩ B →
      (w.1, Q.vec w.2, (1 : ℝ)) ∈ overLines (Q.vec '' (O ∩ B)) ρ (W.vectors B) :=
    fun w hw hwO => (h1' w hwO _).2 (toVec_mem_vectors.2 ⟨hw, hb⟩)
  refine ⟨fun w => τ (Q.toVec w), fun w => σ (Q.toVec w),
    hs hτ fun w hw => h2' w hw.1 hw.2, hs hσ fun w hw => h3' w hw.1 hw.2,
      fun w hw hwO => ?_, fun w hw hwO => ?_⟩
  · obtain ⟨h3, h4, h5⟩ := h1 (Q.toVec w) (h2' w hw hwO)
    have h6 := toVec_mem_vectors.1 ((h1' (τ (Q.toVec w), w.2) hwO _).1 h3)
    refine ⟨h6.1, h4, ?_⟩
    have h7 := (h1' (τ (Q.toVec w), w.2) hwO _).symm.trans (h5.trans (h0' w hwO _))
    rw [toVec_mem_wallVectors, toVec_mem_wallVectors] at h7
    exact ⟨fun h => (h7.1 ⟨h6.1, hb, h⟩).2.2, fun h => (h7.2 ⟨hw, hwO.2, h⟩).2.2⟩
  · obtain ⟨h3, h4⟩ := h2 (Q.toVec w) (h3' w hw hwO)
    exact ⟨(toVec_mem_vectors.1 ((h0' (σ (Q.toVec w), w.2) hwO _).1 h3)).1, h4⟩

/-- **Proper families of manifolds are fibre bundles.**  Let a family of manifolds with boundary be
locally a product over the set `B` of parameters, such that every component of the boundary is a
wall or meets none, and let its part over every compact part of `B` be compact.  If a part of `B`
near each of its points has a smooth contraction in `B` to this point, then the family is a fibre
bundle over `B`. -/
theorem isFibreBundle_of_contraction [FiniteDimensional ℝ Q.Vec]
    (hB : ∀ b ∈ B, ∃ O ∈ 𝓝 b, ∃ ρ : Q.Vec × ℝ → Q.Point, ContDiff ℝ ∞ (fun v => Q.vec (ρ v)) ∧
      ∀ b' ∈ O ∩ B, ρ (Q.vec b', 0) = b' ∧ ρ (Q.vec b', 1) = b ∧ ∀ t, ρ (Q.vec b', t) ∈ B)
    (hW : ∀ w ∈ W.space, w.2 ∈ B → ∃ s s' φ κ,
      IsProductAt (W.vectors B) (W.wallVectors B) (Q.vec '' B) l (Q.toVec w) s s' φ κ)
    (hc : ∀ K ⊆ B, IsCompact K → IsCompact {w ∈ W.space | w.2 ∈ K}) : W.IsFibreBundle B := by
  intro b hb
  obtain ⟨O, hO, ρ, hρ, hOB⟩ := hB b hb
  have hρc : Continuous ρ := by
    simpa only [Function.comp_def, Q.retract_vec] using Q.continuous_retract.comp hρ.continuous
  have hv : ∀ z : (Fin W.dim → ℝ) × Q.Vec × ℝ, (z.1, Q.vec (ρ z.2)) ∈ W.vectors B ↔
      (z.1, ρ z.2) ∈ W.space ∧ ρ z.2 ∈ B := fun z => toVec_mem_vectors (w := (z.1, ρ z.2))
  refine ⟨O, hO, exists_product_of_overLines hb hOB (hasIsomorphicEnds_of_isCompact (l := l)
    (B := Q.vec '' (O ∩ B)) (fun w hw => ?_)
      (fun z hz => ⟨hz.1, image_mono (fun y hy => And.intro hy.1 hy.2.1) hz.2⟩) ?_)⟩
  · obtain ⟨s, s', φ, κ, h⟩ := hW _ ((hv w).1 hw.2).1 ((hv w).1 hw.2).2
    exact ⟨s, s', _, _, isProductAt_overLines hρ (fun b' hb' => (hOB b' hb').2.2) h⟩
  rintro _ ⟨b', hb', rfl⟩
  have := Q.t2Space
  have h := hc ((fun t => ρ (Q.vec b', t)) '' Icc 0 1)
    (image_subset_iff.2 fun t _ => (hOB b' hb').2.2 t)
      (isCompact_Icc.image (hρc.comp (.prodMk_right _)))
  have hΦ : Continuous fun z : (Fin W.dim → ℝ) × Q.Vec × ℝ => (z.1, ρ z.2) :=
    continuous_fst.prodMk (hρc.comp continuous_snd)
  have h' := ((h.image continuous_fst).prod ((isCompact_singleton (x := Q.vec b')).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)))).inter_right (h.isClosed.preimage hΦ)
  refine (congrArg IsCompact (Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩)).mp h'
  · have hz' : z.2 = (Q.vec b', z.2.2) := Prod.ext hz.1.2.1 rfl
    exact ⟨⟨⟨⟨b', hb', hz.1.2.1.symm⟩, trivial⟩,
      (hv z).2 ⟨hz.2.1, hz' ▸ (hOB b' hb').2.2 _⟩⟩, hz.1.2⟩
  · have hz' : (z.1, ρ z.2) ∈ {w ∈ W.space | w.2 ∈ (fun t => ρ (Q.vec b', t)) '' Icc 0 1} :=
      ⟨((hv z).1 hz.1.2).1, z.2.2, hz.2.2, congrArg ρ (Prod.ext hz.2.1.symm rfl)⟩
    exact ⟨⟨⟨_, hz', rfl⟩, hz.2⟩, hz'⟩

/-- Proper families of manifolds are fibre bundles over every set `B` of parameters that is near
each of its points star-shaped, up to the retraction to the parameters. -/
theorem isFibreBundle_of_isCompact [FiniteDimensional ℝ Q.Vec]
    (hB : ∀ b ∈ B, ∀ᶠ b' in 𝓝[B] b, ∀ t ∈ Icc (0 : ℝ) 1,
      Q.retract (Q.vec b' + t • (Q.vec b - Q.vec b')) ∈ B)
    (hW : ∀ w ∈ W.space, w.2 ∈ B → ∃ s s' φ κ,
      IsProductAt (W.vectors B) (W.wallVectors B) (Q.vec '' B) l (Q.toVec w) s s' φ κ)
    (hc : ∀ K ⊆ B, IsCompact K → IsCompact {w ∈ W.space | w.2 ∈ K}) : W.IsFibreBundle B :=
  isFibreBundle_of_contraction (fun b hb => Q.exists_contraction (hB b hb)) hW hc

end FramedFamily

end HigherFusion

end
