/-
The index of a class of the second map by its multiplicities.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedWindowProduct

/-!
# The index of a class of the second map

Let a class of triangles of the second map end at the corner of the window `V` and at a generator
`v` of the cores, and let `ℓ` be the turns at its middle vertex.  Its arc on the meridian passes
the radius of the longitude as often as the multiplicities at the two basepoints differ, and the
turns at `v` are its level less the windings of that arc.  So `(n + q m) V - q ℓ` is
`q (f z - f w + a + A v)` plus the residue of the window.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_entry_arcs`: the arcs and the index.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The radius is passed as often as the whole turns between two angles of one period left of
it. -/
private theorem crossCount_turns {s₀ x y : ℝ} (hx : x ∈ Ico (s₀ - 2 * π) s₀)
    (hy : y ∈ Ico (s₀ - 2 * π) s₀) (i j : ℤ) :
    crossCount s₀ (x + i * (2 * π)) (y + j * (2 * π)) = j - i := by
  have e : ∀ {z : ℝ}, z ∈ Ico (s₀ - 2 * π) s₀ → ∀ l : ℤ,
      ⌊(z + l * (2 * π) - s₀) / (2 * π)⌋ = l - 1 := fun {z} hz l => by
    have hπ := Real.two_pi_pos
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [le_div_iff₀ hπ]; linarith [hz.1]
    · rw [div_lt_iff₀ hπ]; linarith [hz.2]
  rw [crossCount, e hy, e hx]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {R : ℝ × ℝ → ℝ} {Hb : Fin (t + 1) → ℝ → ℝ} {Hγ Hδ : ℝ → ℝ} {M : Fin (t + 1) → ℝ × ℝ → ℝ} {p : S}

omit [RiemannSurface S] [Nonempty S] in
/-- The band lifts of a frame are band lifts. -/
theorem IsBandLifts.of_frame (hM : F.IsBandLifts Hb M) : IsBandLifts F M where
  continuous := hM.continuous
  lift := hM.exp_eq
  period j s θ := by
    rw [hM.add_two_pi, WindingFrame.coreDegree]
    split_ifs <;> simp

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- **The arcs of a class of the second map and its index.** -/
theorem exists_entry_arcs (hM : F.IsBandLifts Hb M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
      (M F.μ) R Hδ) (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (V : ℤ)
    {y v : SymmetricProductSpace S (t + 1)}
    (hv : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
    (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ))
      (torus (range ∘ F.core)) y (D.secondCorner (D.windowResidue V)).1 v)
    {μ : ℤ} (hμ : IsTriangleIndex (range ∘ F.lower) (range ∘ fractionalFamily F δ)
      (range ∘ F.core) ψ μ)
    {f : S → ℤ}
    (hf : HS.IsTriangleMultiplicities F.lower (fractionalFamily F δ) F.core ψ f) :
    ∃ Δa Δb Δc ℓ, HasArcs F.lower (fractionalFamily F δ) F.core p y
        (D.secondCorner (D.windowResidue V)).1 v Δa Δb Δc (μ - 2 * f p) ∧
      (∑ k, update (fun k s => M k (s, translateHeight s)) F.μ Hδ k
          (secondAngles F a₀ q V k + Δb k) = (ℓ : ℤ) * (2 * π)) ∧
      (n + q * m) * V - q * ℓ =
        q * (f F.zPoint - f F.wPoint + a + F.coreGrading Hb v) + (D.windowResidue V : ℕ) := by
  have hl := F.isCurveFamily_lower
  have hd := D.isCurveFamily 2
  have hβ := F.isCurveFamily_core
  have hmid := D.isMiddleCluster
  obtain ⟨g, sa, ea, sb, eb, sc, ec, hconst, hmult, he₁, he₂, he₃, hsum⟩ :=
    exists_triangle_edges hl hd hβ ψ
  have hgf : ∀ {w : S}, w ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core → g w = f w := fun {w} h => by
    have h1 : w ∉ circleSet F.lower := fun h' => h (Or.inl (Or.inl h'))
    have h2 : w ∉ circleSet (fractionalFamily F δ) := fun h' => h (Or.inl (Or.inr h'))
    have h3 : w ∉ circleSet F.core := fun h' => h (Or.inr h')
    exact ((hmult w h1 h2 h3 _).1 (hf w (fun k h => h1 (mem_iUnion.2 ⟨k, h⟩))
      (fun k h => h2 (mem_iUnion.2 ⟨k, h⟩)) fun k h => h3 (mem_iUnion.2 ⟨k, h⟩))).symm
  have hgp : g p = f p := hgf fun h => h.elim (fun h => h.elim (hp 0) (hp 2)) (hp 3)
  have hA : HasArcs F.lower (fractionalFamily F δ) F.core p y
      (D.secondCorner (D.windowResidue V)).1 v (ea - sa) (eb - sb) (ec - sc) (μ - 2 * f p) :=
    ⟨ψ, μ, g, sa, ea, sb, eb, sc, ec, hμ,
      fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
        (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
      hconst, he₁, he₃, he₂, hsum, rfl, rfl, rfl, by rw [hgp]⟩
  obtain ⟨h₂, h₄, h₅⟩ := D.secondCorner_window hδ V
  -- the angles at the last corner
  set r : Fin (t + 1) → ℝ := fun k => coreAngles F q n m a ε (b + c) V k - (ec k - sc k) with hr
  have hv' : SymmetricProductSpace.mk (fun k => F.core k (Circle.exp (r k))) = v := by
    refine (congrArg _ (funext fun k => congrArg (F.core k) ?_)).trans he₂.start
    rw [hr, Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq hβ h₄ he₂.finish k, div_div_cancel]
  set ρ := torusParam F.core v
  have hmk := mk_torusParam hv.2
  have hexp : ∀ k, Circle.exp (r k) = ρ k := fun k => by
    rw [exp_eq_of_mk_eq hβ hv'
      (s' := fun j => F.coreAngle j (ρ j)) (by simpa only [F.exp_coreAngle] using hmk) k,
      F.exp_coreAngle]
  choose i hi using fun k => Circle.exp_eq_exp.1 ((hexp k).trans (F.exp_coreAngle k (ρ k)).symm)
  obtain ⟨e, he⟩ := mk_mem_torus_iff.1 (hmk.symm ▸ hv.1 :
    SymmetricProductSpace.mk (fun j => F.core j (ρ j)) ∈ torus (range ∘ F.lower))
  set A := F.coreGrading Hb v with hAdef
  have hsum' : ∑ k, M k (r k, 0) = (i F.μ - A : ℤ) * (2 * π) := by
    have : ∀ k, M k (r k, 0) =
        (turns (Hb k) (F.coreAngle k (ρ k)) + i k * F.coreDegree k : ℤ) * (2 * π) := fun k => by
      rw [hi k, hM.add_int_mul, hM.apply_crossing k (e k) (ρ k) (he k) 0 (by simp)]
      push_cast
      ring
    simp only [this, ← Finset.sum_mul, ← Int.cast_sum, Finset.sum_add_distrib]
    rw [hAdef, WindingFrame.coreGrading, F.baseTurns_eq_sum]
    simp [WindingFrame.coreDegree, ρ, add_comm]
  have hℓ : ∑ k, update (fun k s => M k (s, translateHeight s)) F.μ Hδ k
      (secondAngles F a₀ q V k + (eb - sb) k) = (i F.μ - A : ℤ) * (2 * π) := by
    obtain ⟨-, hl₃, hl₄⟩ := isMeridianLift (φ := φ) (IsBandLifts.of_frame hM) hγ hδ
    have := hA.lift_sum hl hd hβ F.map_lower hl₃.isLift hl₄.isLift h₂ hv'
    simp only [hr, Pi.sub_apply, sub_add_cancel] at this ⊢
    have h5 : ∑ k, M k (r k, 0) = _ := hsum'
    simp only [hr] at h5
    linarith
  refine ⟨_, _, _, _, hA, hℓ, ?_⟩
  -- the passages of the radius
  have hq : 0 < q := D.second.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  set k₀ : ℤ := (n + q * m) * V % q
  set Q : ℤ := (n + q * m) * V / q
  have hres : ((D.windowResidue V : ℕ) : ℤ) = k₀ := by
    rw [show k₀ = n * V % q by
      simp only [k₀]; rw [add_mul, mul_assoc, Int.add_mul_emod_self_left]]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hqz.ne')
  have h0 : 0 ≤ k₀ := Int.emod_nonneg _ hqz.ne'
  have h1 : k₀ < q := Int.emod_lt_of_pos _ hqz
  have hρθ : b + c + ε * k₀ - π ∈ Ico (F.s₀ - 2 * π) F.s₀ := by
    have h0' : (0 : ℝ) ≤ k₀ := by exact_mod_cast h0
    have h1' : (k₀ : ℝ) + 1 ≤ q := by exact_mod_cast h1
    have := hmid.width_pos
    constructor <;> nlinarith [hmid.lt_left, hmid.le_right]
  have hend : coreAngles F q n m a ε (b + c) V F.μ =
      b + c + ε * k₀ - π + (Q - a : ℤ) * (2 * π) := by
    rw [coreAngles, update_self, show (n + q * m) * V = k₀ + Q * q by
      linarith [Int.mul_ediv_add_emod ((n + q * m) * V) q],
      slotLevel_add_mul hq, IsMiddleCluster.slotLevel_residue h0 h1]
    push_cast
    ring
  have hoff : F.core F.μ (Circle.exp F.s₀) ∉
      circleSet F.lower ∪ circleSet (fractionalFamily F δ) := by
    rw [F.core_exp]
    exact fun h => h.elim (F.notMem_lower (by simp))
      (D.second.segment_notMem (by norm_num) fun j => hmid.radius_ne hq j (by norm_num))
  have hzw := D.second.sub_eq_of_hasJump_core hmid
    (((DomainBoundary.isClosed_curves hl).union (DomainBoundary.isClosed_curves hd)).union
      (DomainBoundary.isClosed_curves hβ)) hconst subset_rfl (he₂.jump F.μ F.s₀ hoff)
  have hpt : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ≠ 0 →
      g (F.band F.μ (F.s₀, x)) = f (F.band F.μ (F.s₀, x)) := fun hx h0 =>
    hgf (D.second.point_notMem hx h0 fun j => hmid.radius_ne hq j hx)
  rw [WindingFrame.zPoint, WindingFrame.wPoint, hpt (by norm_num) (by norm_num),
    hpt (by norm_num) (by norm_num)] at hzw
  rw [← crossCount_eq_of_length (exp_eq_of_mk_eq hβ hv' he₂.start F.μ)
      (show coreAngles F q n m a ε (b + c) V F.μ - r F.μ = ec F.μ - sc F.μ by simp [hr]),
    hend, hi F.μ, show F.coreAngle F.μ (ρ F.μ) = coreLevel F.s₀ (ρ F.μ) from if_pos rfl,
    crossCount_turns (coreLevel_mem _ _) hρθ] at hzw
  rw [hres, WindingFrame.zPoint, WindingFrame.wPoint, hzw]
  linarith [Int.mul_ediv_add_emod ((n + q * m) * V) q, show k₀ = (n + q * m) * V % q from rfl,
    show Q = (n + q * m) * V / q from rfl]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
