/-
Paths to the marked point of a surface and to the vertical arc over it.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.PinnedSurface

/-!
# Tracks of a vertical arc

A path on a surface with one marked point that ends on the line along the framing can be continued
to the marked point, and in the cylinder to the parallel copy of the vertical arc.

## Main definitions

* `FurtherTheory.GraphHQFT.trackClass`: the image of a track under a map of the surface.
* `FurtherTheory.GraphHQFT.landing`: the continuation to the marked point.
-/

open Set Filter Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

section TrackClass

variable {X : Type*} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {p : M.Point}
  {a : M.marks}

/-- The class of the image of a track under a map that is defined in the marked points as well. -/
def trackClass (f : C(M.M, X)) (γ : M.Track p a) : Path.Homotopic.Quotient (f p.1) (f a) :=
  Quot.lift (fun γ => Path.Homotopic.Quotient.mk (γ.1.map f.continuous))
    (fun _ _ h => Path.Homotopic.Quotient.eq.2 ⟨h.choose.map f⟩) γ

/-- Loops with the element `1` do not change it. -/
theorem trackClass_comp {G : Type*} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
    (g : M.mapClass.Rep) (f : C(M.M, X)) (hf : ∀ m, g.1.1 m = f m) {β : M.Loop p}
    (hβ : MarkedSurface.elem φ β = 1) (γ : M.Track p a) :
    trackClass f (γ.comp β) = trackClass f γ := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  induction γ using Quot.ind with | mk γ =>
  have e : x = f p.1 := (g.1.2 p.1 p.2).symm.trans (hf p.1)
  have h : MarkedSurface.elem φ (p := p) (.mk β) = φ (.op (FundamentalGroup.fromPath
      (.mk (((β.map continuous_subtype_val).map f.continuous).cast e e)))) :=
    (congrArg (Quotient.lift _ _) g.2.symm).trans (congrArg
      (fun q => φ (.op (FundamentalGroup.fromPath (.mk q)))) (Path.ext (funext fun s => hf (β s))))
  have h₁ := φ.injective ((h.symm.trans hβ).trans (map_one φ).symm)
  have h₂ : ∀ {y : X} (e : x = y) (q : Path y y),
      Path.Homotopic.Quotient.mk (q.cast e e) = .refl x →
        Path.Homotopic.Quotient.mk q = .refl y := by
    rintro _ rfl q h
    exact h
  have h₃ := h₂ e _ (congrArg MulOpposite.unop h₁)
  change Path.Homotopic.Quotient.mk
    (((β.map continuous_subtype_val).trans γ.1).map f.continuous) = _
  rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, h₃, Path.Homotopic.Quotient.refl_trans]
  rfl

theorem eq_refl_of_trans {y z w : X} {α : Path.Homotopic.Quotient y z}
    {β : Path.Homotopic.Quotient z z} {γ : Path.Homotopic.Quotient z w}
    (h : (α.trans β).trans γ = α.trans γ) : β = .refl z := by
  have h₁ := congrArg (fun δ => α.symm.trans (δ.trans γ.symm)) h
  simpa [← Path.Homotopic.Quotient.trans_assoc α.symm] using h₁

end TrackClass

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2} {i : ℝ × ℝ → M.M}
  (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))

include hi in
theorem continuous_line : Continuous fun s : I => i (1 / 2, 1 - s) := by
  have h : Continuous fun s : I => upright M i (1 / 2, 1 / 2, 1 - s) := by
    obtain ⟨U, -, hb, hs, -⟩ := hi
    refine hs.continuousOn.comp_continuous (by fun_prop) fun s => ⟨hb ?_, ?_⟩
    · exact ⟨by norm_num, by norm_num, by linarith [s.2.2], by linarith [s.2.1]⟩
    · exact ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  exact continuous_snd.comp ((pair (M := M)).continuous.comp h)

/-- The line along the framing arrives in the marked point from the direction of the framing. -/
theorem tendsto_line : Tendsto (fun s : I => i (1 / 2, 1 - s)) (𝓝[<] 1) (approach (i (1 / 2, 0))
    (rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2)) (framing i) (framing_ne_zero hi))) := by
  have h := mdifferentiableAt_line hi
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z => i (1 / 2, z)) 0
  have hD : HasFDerivWithinAt (fun z => extChartAt (𝓡 2) (i (1 / 2, 0)) (i (1 / 2, z))) D
    (range 𝓘(ℝ, ℝ)) 0 := h.hasMFDerivAt.2
  rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at hD
  have hu : Tendsto (fun s : I => (1 - s : ℝ)) (𝓝[<] 1) (𝓝 0) :=
    ((by fun_prop : Continuous fun s : I => (1 - s : ℝ)).tendsto' _ _ (sub_self 1)).mono_left
      nhdsWithin_le_nhds
  let v : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)) := rayOfNeZero ℝ _ (framing_ne_zero hi)
  have hv : NormedSpace.normalize v.someVector = NormedSpace.normalize (framing i) := by
    obtain ⟨r, hr, e⟩ := ((ray_eq_iff (framing_ne_zero hi) v.someVector_ne_zero).1
      v.someVector_ray.symm).exists_pos_left (framing_ne_zero hi) v.someVector_ne_zero
    rw [← e, NormedSpace.normalize_smul_of_pos hr]
  refine tendsto_inf.2 ⟨h.continuousAt.tendsto.comp hu, tendsto_comap_iff.2 ?_⟩
  change Tendsto _ _ (𝓝 (NormedSpace.normalize v.someVector))
  rw [hv]
  refine tendsto_normalize hD hu (v := (1 : ℝ)) ?_ (framing_ne_zero hi)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < 1 - s := sub_pos.2 hs
  simp [NormedSpace.normalize, abs_of_pos hs', hs'.ne']

variable (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  {X : Type*} [TopologicalSpace X] {x : X} {G A : Type} [CommGroup G] [CommGroup A]
  (φ : FundamentalGroup.Concat X x ≃* G) (a : A) (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The outgoing surface of the cylinder, off the arc. -/
def offArc : C(↥({i (1 / 2, 0)} : Set M.M)ᶜ, ↥(strandLine φ a hi h f hf).graph.supportᶜ) :=
  ⟨fun m => ⟨M.slice ⊤ m, fun hm => m.2 ((slice_mem_column hi h).1 hm)⟩,
    ((M.continuous_slice ⊤).comp continuous_subtype_val).subtype_mk _⟩

/-- Points of the line along the framing are above the arc. -/
theorem slice_mem_above {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : (M.slice ⊤ (i (1 / 2, z)) :
    M.cylinderCobordism.W) ∈ (strandLine φ a hi h f hf).graph.above (.inl (0 : Fin 1)) :=
  ⟨(1 / 2, 1, z), ⟨⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩, hz.1⟩,
    congrArg₂ M.slice (projIcc_right _) (third_half z)⟩

include hi in
theorem line_ne {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) : i (1 / 2, z) ≠ i (1 / 2, 0) := fun e => by
  have hz' : ((1 / 2, 1 / 2, z) : ℝ × ℝ × ℝ) ∈ box :=
    ⟨by norm_num, by norm_num, by linarith [hz.1], hz.2⟩
  have h : upright M i (1 / 2, 1 / 2, z) = upright M i (1 / 2, 1 / 2, 0) := congrArg (M.slice _) e
  exact hz.1.ne' (congrArg (·.2.2) (hi.injOn_box hz' half_mem_box h))

variable {φ a f hf} {p : (pin hi h φ a f hf).Point} {b : ↥({i (1 / 2, 0)} : Set M.M)ᶜ}
  (hb : (b : M.M) = i (1 / 2, 1)) (ρ : Path p.1 b)

/-- The path `ρ`, continued along the framing to the marked point. -/
def landing : (pin hi h φ a f hf).Arrival p ⟨i (1 / 2, 0), rfl⟩ :=
  ⟨(ρ.map continuous_subtype_val).trans ⟨⟨fun s => i (1 / 2, 1 - s), continuous_line hi⟩,
      (congrArg (fun z => i (1 / 2, z)) (sub_zero 1)).trans hb.symm,
      congrArg (fun z => i (1 / 2, z)) (sub_self 1)⟩,
    MarkedSurface.trans_notMem ρ fun t ht => line_ne hi ⟨sub_pos.2 ht, sub_le_self _ t.2.1⟩,
    MarkedSurface.tendsto_trans _ (tendsto_line hi)⟩

/-- If a loop before the path does not change the class of its image, the image of the loop is
null-homotopic. -/
theorem homotopic_of_trackClass_eq {β : Path b b}
    (e : trackClass f (landing hi h hb (ρ.trans β)).track =
      trackClass f (landing hi h hb ρ).track) :
    (β.map (f.continuous.comp continuous_subtype_val)).Homotopic (.refl _) := by
  let κ : Path (b : M.M) (i (1 / 2, 0)) := ⟨⟨fun s => i (1 / 2, 1 - s), continuous_line hi⟩,
    (congrArg (fun z => i (1 / 2, z)) (sub_zero 1)).trans hb.symm,
    congrArg (fun z => i (1 / 2, z)) (sub_self 1)⟩
  have hg := f.continuous.comp (continuous_subtype_val (p := (· ∈ ({i (1 / 2, 0)} : Set M.M)ᶜ)))
  have h₁ (ρ : Path p.1 b) : trackClass f (landing hi h hb ρ).track =
      (Path.Homotopic.Quotient.mk (ρ.map hg)).trans (.mk (κ.map f.continuous)) :=
    congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _)
  have h₂ : (Path.Homotopic.Quotient.mk (ρ.map hg)).trans (.mk (β.map hg)) =
      .mk ((ρ.trans β).map hg) := congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _).symm
  refine Path.Homotopic.Quotient.eq.1 (eq_refl_of_trans (α := .mk (ρ.map hg))
    (γ := .mk (κ.map f.continuous)) ?_)
  rw [h₂]
  exact (h₁ _).symm.trans (e.trans (h₁ ρ))

/-- In the cylinder it can be led to the parallel copy of the arc when it reaches the line along the
framing. -/
theorem landing_climb {w : ↥(strandLine φ a hi h f hf).graph.supportᶜ}
    {η : Path (offArc hi h φ a f hf b) w}
    (hη : ∀ s, (η s).1 ∈ (strandLine φ a hi h f hf).graph.above (.inl (0 : Fin 1))) (t : I) :
    ((t : ℝ) ≤ 1 / 2 → (((ρ.map (offArc hi h φ a f hf).continuous).trans η) t).1 =
      M.slice ⊤ ((landing hi h hb ρ).1 t)) ∧
    ((1 / 2 : ℝ) ≤ t → (((ρ.map (offArc hi h φ a f hf).continuous).trans η) t).1 ∈
      (strandLine φ a hi h f hf).graph.above (.inl (0 : Fin 1)) ∧
        (t < 1 → M.slice ⊤ ((landing hi h hb ρ).1 t) ∈
          (strandLine φ a hi h f hf).graph.above (.inl (0 : Fin 1)))) := by
  have h₁ (ht : (t : ℝ) ≤ 1 / 2) (ht' : (1 / 2 : ℝ) ≤ t) :
      (⟨2 * t, by linarith, by linarith⟩ : I) = 1 := Subtype.ext (by linarith : (2 * t : ℝ) = 1)
  have h₂ : M.slice ⊤ (b : M.M) ∈ (strandLine φ a hi h f hf).graph.above (.inl (0 : Fin 1)) :=
    hb ▸ slice_mem_above hi h φ a f hf ⟨one_pos, le_rfl⟩
  unfold landing
  rw [Path.trans_apply, Path.trans_apply]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [dif_pos ht, dif_pos ht]
    rfl
  · split_ifs with h₀
    · rw [h₁ h₀ ht, Path.target, Path.target]
      exact ⟨h₂, fun _ => h₂⟩
    · refine ⟨hη _, fun h₃ => slice_mem_above hi h φ a f hf ?_⟩
      have h₃ : (t : ℝ) < 1 := h₃
      constructor
      · change (0 : ℝ) < 1 - (2 * t - 1)
        linarith
      · change 1 - (2 * t - 1 : ℝ) ≤ 1
        linarith

end FurtherTheory.GraphHQFT
