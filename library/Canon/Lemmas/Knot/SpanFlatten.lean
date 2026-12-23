/-
Flattening a spanning surface along a connected transverse level.
-/
import Canon.Lemmas.Knot.Spanning
import Canon.Lemmas.Knot.SpanFlowBox
import Canon.Lemmas.Knot.ArcStraighten
import Canon.Lemmas.Knot.LevelFlatten
import Canon.Lemmas.Knot.LevelPlane
import Canon.Lemmas.Knot.SpanningImage
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.PlaneCircleComplement
import Canon.Lemmas.Knot.WindowLevel
import Canon.Lemmas.Knot.LevelArc

/-!
# Flattening a spanning surface along a connected level

Let `F` be a spanning surface of a curve `C` that is the unit circle of the plane `x₂ = 0` in a
slab `|x₀| < η`, and let the plane `x₀ = c` of the slab be transverse to `F` and `C` and meet `F`
in a connected set.  That set is a smooth arc between the two points of the circle on the plane.
After the flow box (`Knot.exists_diffeomorph_product_of_transverse`) the surface is the product
of the arc with an interval near the plane; an isotopy of the plane that carries the arc to its
chord (`Knot.exists_isotopy_arc_chord`), corrected level by level by a similarity that puts the
two points of `C` back, gives a diffeomorphism of `ℝ³` that fixes `C` and carries `F` to a
surface which is the flat unit disc near the plane
(`Knot.exists_diffeomorph_flat_of_level_isotopy`).

## Main statement

* `Knot.IsSpanning.exists_flat_of_isConnected`
-/

open scoped Manifold ContDiff
open Set

namespace Knot

/-- **Flattening a connected regular level.**  Let `F` be a spanning surface of a curve `C` that
is the unit circle of the plane `x₂ = 0` in the slab `|x₀| < η`, and let `x₀ = c` be a plane of
the slab that is transverse to `F` and to `C` and meets `F` in a connected set.  Then some
spanning surface of `C` homeomorphic to `F` is the flat unit disc near that plane. -/
theorem IsSpanning.exists_flat_of_isConnected {C F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning C F) {η c : ℝ} (hη : η < 1)
    (hC : C ∩ {p | |p 0| < η} = planeCircle ∩ {p | |p 0| < η}) (hc : |c| < η)
    (hreg : IsRegularLevel C F c)
    (hconn : IsConnected (F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) :
    ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧ Nonempty (F' ≃ₜ F) ∧
      ∃ δ > 0, F' ∩ {p | |p 0 - c| < δ} = planeDisc ∩ {p | |p 0 - c| < δ} := by
  set r : ℝ := √(1 - c ^ 2) with hr
  -- the slab around the level `c` inside the slab `|x₀| < η`
  set η' : ℝ := (η - |c|) / 2 with hη'
  have hη'pos : 0 < η' := by rw [hη']; linarith
  have hslab : ∀ p : EuclideanSpace ℝ (Fin 3), |p 0 - c| < η' → |p 0| < η := by
    intro p hp
    have : |p 0| ≤ |p 0 - c| + |c| := by
      simpa using abs_add_le (p 0 - c) c
    rw [hη'] at hp
    linarith
  have hC' : C ∩ {p | |p 0 - c| < η'} = planeCircle ∩ {p | |p 0 - c| < η'} := by
    ext p
    have := Set.ext_iff.1 hC p
    simp only [mem_inter_iff, mem_ofPred_eq] at this ⊢
    constructor
    · rintro ⟨hpC, hp⟩
      exact ⟨(this.1 ⟨hpC, hslab p hp⟩).1, hp⟩
    · rintro ⟨hpC, hp⟩
      exact ⟨(this.2 ⟨hpC, hslab p hp⟩).1, hp⟩
  -- the two points of the edge on the level
  obtain ⟨hCc, -⟩ := inter_level_eq_pair_of_window hη hC hc
  -- the arc, its straightening, the flow box
  obtain ⟨α, hα, hαreg, hαinj, hα0, hα1, hαF⟩ :=
    hF.exists_arc_of_isConnected_level hreg hconn hCc
  obtain ⟨ψ, χ, hψ, hχ, hχψ, hψχ, hψ0, hψα⟩ := exists_isotopy_arc_chord hα hαinj hαreg
  obtain ⟨ε, hε, Φ, hεη, hΦ0, hΦa, hΦη, hΦF, hΦC⟩ :=
    exists_diffeomorph_product_of_transverse hη'pos
      (hF.isCompact.inter_right (isClosed_le
        (continuous_abs.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous).sub
          continuous_const)) continuous_const))
      hF.isClosed_edge hF.subset (fun p hp _ => hF.interior p hp) (fun p hp _ => hF.edge p hp)
      (fun p hp hpc => hreg.1 p hp.1 hpc) (fun p hp hpc => hreg.2 p hp hpc)
  -- the level of `F` in planar coordinates is the arc
  have hlevel : {w : ℂ | (!₂[c, w.re, w.im] : EuclideanSpace ℝ (Fin 3)) ∈ F} = α '' Icc 0 1 := by
    ext w
    constructor
    · intro hw
      have hmem : levelPoint c w ∈ F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} :=
        ⟨hw, levelPoint_apply_zero c w⟩
      rw [hαF] at hmem
      obtain ⟨t, ht, hte⟩ := hmem
      exact ⟨t, ht, levelPoint_injective c hte⟩
    · rintro ⟨t, ht, rfl⟩
      have hmem : levelPoint c (α t) ∈ F ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c} := by
        rw [hαF]; exact ⟨t, ht, rfl⟩
      exact hmem.1
  have hψA : ψ 1 '' {w : ℂ | (!₂[c, w.re, w.im] : EuclideanSpace ℝ (Fin 3)) ∈ F} =
      segment ℝ (-((r : ℝ) : ℂ)) ((r : ℝ) : ℂ) := by
    rw [hlevel, segment_eq_image_lineMap]
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨w, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      rw [hψα t ht, hα0, hα1, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul]
      ring
    · rintro ⟨t, ht, rfl⟩
      refine ⟨α t, ⟨t, ht, rfl⟩, ?_⟩
      rw [hψα t ht, hα0, hα1, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, Complex.real_smul]
      ring
  have hψm : ψ 1 (-((r : ℝ) : ℂ)) = -((r : ℝ) : ℂ) := by
    have := hψα 0 (left_mem_Icc.2 zero_le_one)
    rw [hα0] at this
    simpa using this
  have hψp : ψ 1 ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := by
    have := hψα 1 (right_mem_Icc.2 zero_le_one)
    rw [hα1, hα0] at this
    simpa using this
  obtain ⟨G, δ, hδ, -, -, -, hGC, hGF⟩ :=
    exists_diffeomorph_flat_of_level_isotopy
      (by rw [hη']; linarith [abs_nonneg c] : |c| + η' < 1) hC' Φ hε hεη hΦ0 hΦa hΦη
      hΦF hΦC ψ χ hψ hχ hχψ hψχ hψ0 hψA hψm hψp
  have hGCim : G '' C = C := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [hGC q hq]; exact hq
    · intro hp
      exact ⟨p, hp, hGC p hp⟩
  refine ⟨G '' F, ?_, ⟨(G.toHomeomorph.image F).symm⟩, δ, hδ, hGF⟩
  have := hF.image_diffeomorph G
  rwa [hGCim] at this

end Knot
