/-
The count on the diagonal of the hook of a class of a twisted curve.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalRelation
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiralOdd

/-!
# The count beside a generator of a class

The generator of the class of `t` over a generator `p` of the knot's diagram is the start of the
spiral of the residue and the label of its strand, whose top is the corner of the residue of `t`
and whose end is `p`.  A selected triangle between them on the hook of `⌊t / q⌋` has a domain that
is zero at one far point, so at all, also at a far basepoint.  A triangle free of that basepoint
has, without a domain outside the spiral, the difference of the label, so it is selected, and
being zero at one far point it has the turns missed at `w`.  So the selected triangles are the
rigid triangles at the spiral, which are oddly many.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.self_values`: a domain back to its generator.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.natCard_selected_self`: the count.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- A strand below `q m` is that of its residue and the label of its turns less `a`. -/
theorem descentStrand_eq {q m : ℕ} [NeZero m] (a : ℕ) {j : ℤ} (h0 : 0 ≤ j) (h1 : j < q * m)
    {k : Fin q} (hk : j % q = ((k : ℕ) : ℤ)) :
    IsTwistedSystem.descentStrand q a k ((j / q - a : ℤ) : ZMod m) = j := by
  have hq : (0 : ℤ) < q := by exact_mod_cast k.pos
  have hv : ((((j / q - a : ℤ) : ZMod m) + (a : ZMod m)).val : ℤ) = j / q := by
    rw [show ((j / q - a : ℤ) : ZMod m) + (a : ZMod m) = ((j / q : ℤ) : ZMod m) by push_cast; ring,
      ZMod.val_intCast, Int.emod_eq_of_lt (Int.ediv_nonneg h0 hq.le)
        ((Int.ediv_lt_iff_lt_mul hq).2 (by linarith))]
  rw [IsTwistedSystem.descentStrand, hv, ← hk]
  exact Int.emod_add_mul_ediv j q

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
  {x₀ : ℝ} {t : ℤ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The height of the class in the descent is that of the spiral. -/
theorem crossHeight_eq_spiralHeight [NeZero m] {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) (k : Fin q) (l : ZMod m)
    (hj : descentStrand q a k l ∈ Ico (max 0 (-n)) (q * m + min 0 n)) :
    crossHeight (twistLevel q n m a ε (b + c)) (coreLevel F.s₀ (ρ F.μ)) (descentStrand q a k l) =
      spiralHeight F q a ε (b + c) ρ k l := by
  obtain ⟨i, hi⟩ := exists_coreLevel_mem hρ
  have hwin := isClassWindow_twistLevel (n := n) D.second.gap.toIsSlotGap D.second.strands.pos
    D.width_pos
    (show |b + c - F.s₀| + ε * q < η by
      rw [abs_of_pos (by linarith [D.radius_lt])]
      linarith [D.lt_gap, D.neg]) D.turns_lt
  obtain ⟨h1, h2⟩ := D.descentHeight_spec hi (descentStrand_mem (a := a) k l)
  exact ((hwin.crossHeight_spec hi (coreLevel_mem _ _) hj).2 _
    (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2).symm

/-- The generator of the class over `v` stands at the start of its spiral. -/
theorem eq_spiral_start [NeZero m] {P : Type*} {cP : P → Fin (t₀ + 1)} {X : P → ℝ → ℝ}
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
    {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ))
    {v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))}
    (hrange : generatorStrand F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
    {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ))}
    (hx : torusParam (fractionalFamily F δ) x.1 = largeTuple F.μ a₀ δ₀ q (n + q * m)
      (twistLevel q n m a ε (b + c)) F.s₀ (torusParam F.core v.1) (generatorStrand F q a Hb t v)) :
    x.1 = SymmetricProductSpace.mk fun i => fractionalFamily F δ i
      ((D.twistTuple hX hη (.inr ((⟨torusParam F.core v.1, isCrossingTuple_torusParam v⟩, k),
        ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m)))).1 i) := by
  set j := generatorStrand F q a Hb t v with hjd
  set ρ := torusParam F.core v.1
  have hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ := isCrossingTuple_torusParam v
  have hdesc := descentStrand_eq a ((le_max_left _ _).trans hrange.1)
    (by linarith [hrange.2, min_le_left 0 n] : j < q * m) ((generatorStrand_emod v).trans hk)
  obtain ⟨hθ, hlev⟩ := D.crossHeight_spec hρ hrange
  set l : ZMod m := ((j / q - a : ℤ) : ZMod m)
  have hheight : crossHeight (twistLevel q n m a ε (b + c)) (coreLevel F.s₀ (ρ F.μ)) j =
      spiralHeight F q a ε (b + c) ρ k l := by
    have := D.crossHeight_eq_spiralHeight hρ k l (hdesc.symm ▸ hrange)
    rwa [hdesc] at this
  rw [← mk_torusParam (c := fractionalFamily F δ) x.2.2]
  refine congrArg _ (funext fun i => ?_)
  rw [hx, largeTuple, ← band_spiral_start D k l hX hη ⟨ρ, hρ⟩ i]
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [update_self, fractionalFamily_self,
      D.second.apply_strandParam _ (hθ.le.trans (by norm_num)), hlev, WindingFrame.cutLevel,
      WindingFrame.cutHeight, if_pos rfl, if_pos rfl, hheight, spiralHeight]
  · rw [update_of_ne hi, WindingFrame.cutHeight, if_neg hi]
    conv_lhs => rw [← (isCutPosition_spiralHeight D hρ k l).exp_cutLevel i,
      fractionalFamily_exp δ hi]

variable (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  {Q K' : Set S} {circ : S → Fin (t₀ + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qd : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch qd) (hHK : Disjoint F.halfBands K')
  (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
  {p : S} (hpQ : p ∈ Q) (hpδ : p ∉ circleSet (fractionalFamily F δ))
  (hadmw : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))})
  (hadmz : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
  (hadmp : IsAdmissibleDiagram univ F.lower F.core {p})

include hx₀ hfar hHK hwQ hzQ hpQ hpδ hadmw hadmz hadmp

/-- **A domain back to its generator** that vanishes at a basepoint or at the far point `p` has
the turns missed at `w`, those in excess at `z`, and vanishes at `p`. -/
theorem self_values {ρ : Fin (t₀ + 1) → Circle} {j : ℤ} (hj0 : 0 ≤ j) (hj1 : j < q * m) {θ : ℝ}
    {f : S → ℤ}
    (h : IsSelectedDomain F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ ρ j θ
      (SymmetricProductSpace.mk fun i => F.core i (ρ i)) f)
    (hcase : f F.wPoint = 0 ∨ f F.zPoint = 0 ∨ f p = 0) :
    f F.wPoint = max ((a : ℤ) - j / q) 0 ∧ f F.zPoint = max (j / q - (a : ℤ)) 0 ∧ f p = 0 := by
  obtain ⟨g, hg⟩ := h.exists_extension D.second hx₀
  obtain ⟨hw, hz⟩ := D.far_values hx₀ h hj0 hj1 hg
  have hwo := WindingFrame.far_mem_outside hfar hHK hwQ
  have hzo := WindingFrame.far_mem_outside hfar hHK hzQ
  have hpo := WindingFrame.far_mem_outside hfar hHK hpQ
  have hnw := (hg.2 _ hwo).1
  have hnz := (hg.2 _ hzo).1
  have hp : f p = g p := (hg.2 _ hpo).2.self_of_nhds
    ⟨⟨mem_univ _, not_or.2 ⟨fun e => hpo.1.2 (Or.inl e), hpδ⟩⟩, fun e => hpo.1.2 (Or.inr e)⟩
  have hr := h.isRadialDomain D.second
  have key : ∀ u, u ∈ Q → IsAdmissibleDiagram univ F.lower F.core {u} → g u = 0 →
      ∀ v ∈ Q, g v = 0 := fun u hu hadm hgu v hv =>
    hr.eq_zero hfar hHK hg h.crossing rfl hu hadm hgu hv
  have hall : ∀ v ∈ Q, g v = 0 := by
    rcases hcase with h0 | h0 | h0
    · exact key _ hwQ hadmw (by omega)
    · exact key _ hzQ hadmz (by omega)
    · exact key _ hpQ hadmp (by omega)
  have := hall _ hwQ
  have := hall _ hzQ
  have := hall _ hpQ
  omega

variable [Nonempty S] (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) [NeZero m]
  (hfarBand : ∀ j (r : ℝ × ℝ), |r.2| ≤ 1 / 2 → F.band j r ≠ p)
  (hM : F.IsBandLifts Hb M)
  (hHw : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c)
    (twistLevel q n m a ε (b + c)) δ (M F.μ) R Hw)
  (hcut : ∀ i : ℤ, δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower)
  {P : Type*} {cP : P → Fin (t₀ + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

include hfarBand hM hHw hcut hX hη

/-- **The count beside a generator.**  The selected triangles on the hook from the point of the
class of `t` over `v` through the corner of its residue to `v` are the rigid triangles at the
spiral. -/
theorem natCard_selected_self
    (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (hrange : generatorStrand F q a Hb t v ∈ Ico (max 0 (-n)) (q * m + min 0 n))
    {k : Fin q} (hk : t % q = ((k : ℕ) : ℤ))
    (hrig : WindingFrame.IsRigidOutside (M := D.quadruple p hp) F (torusParam F.core v.1)
      (descentLevel q m a ε (b + c) (descentStrand q a k
        ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m)))
      (coreLevel F.s₀ (torusParam F.core v.1 F.μ))
      (spiralHeight F q a ε (b + c) (torusParam F.core v.1) k
        ((generatorStrand F q a Hb t v / q - a : ℤ) : ZMod m)) 0 2 3)
    {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ))}
    (hx : torusParam (fractionalFamily F δ) x.1 = largeTuple F.μ a₀ δ₀ q (n + q * m)
      (twistLevel q n m a ε (b + c)) F.s₀ (torusParam F.core v.1) (generatorStrand F q a Hb t v))
    {y : ↥(torus (range ∘ fractionalFamily F δ) ∩ torus (range ∘ F.core))}
    (hy : y.1 = SymmetricProductSpace.mk fun j =>
      fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))
    (Δ : MultiAnalyticData (D.quadruple p hp))
    {Jab Jbc Jac : (D.quadruple p hp).PathOn} {T₀ : ℝ}
    {J : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
      TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 2) (range ∘ (D.quadruple p hp).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ (show (D.quadruple p hp).FamilyOn from J)) :
    Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ fractionalFamily F δ) (range ∘ F.core) J
        (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ) (range ∘ F.core)
          F.wPoint F.zPoint (fun v => F.coreGrading Hb v) (t / q)) x.1 y.1 v.1 //
      IsTriangleMultiplicity F.wPoint u.1.1.1
        ((F.coreGrading Hb v.1 - t / q).toNat : ℤ)} =
      (rigidTriangles (range ∘ F.lower) (range ∘ fractionalFamily F δ) (range ∘ F.core)
        (fun _ : Fin 1 => p) J x.1 y.1 v.1).ncard := by
  classical
  set ρ := torusParam F.core v.1 with hρd
  set j := generatorStrand F q a Hb t v with hjd
  have hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ := isCrossingTuple_torusParam v
  have hq := D.second.strands.pos
  have hj0 : 0 ≤ j := (le_max_left _ _).trans hrange.1
  have hj1 : j < q * m := by linarith [hrange.2, min_le_left 0 n]
  have hjk : j % q = ((k : ℕ) : ℤ) := (generatorStrand_emod v).trans hk
  set l : ZMod m := ((j / q - a : ℤ) : ZMod m) with hld
  obtain ⟨hθ, hlev⟩ := D.crossHeight_spec hρ hrange
  set θ := crossHeight (twistLevel q n m a ε (b + c)) (coreLevel F.s₀ (ρ F.μ)) j
  have hxmk : x.1 = SymmetricProductSpace.mk fun i => fractionalFamily F δ i
      (update ρ F.μ (strandParam a₀ δ₀ q (n + q * m) j θ) i) :=
    (mk_torusParam (c := fractionalFamily F δ) x.2.2).symm.trans
      (congrArg _ (funext fun i => by rw [hx]; rfl))
  have hvmk : v.1 = SymmetricProductSpace.mk fun i => F.core i (ρ i) :=
    (mk_torusParam (c := F.core) v.2.2).symm
  have hxs : x.1 = SymmetricProductSpace.mk fun i => fractionalFamily F δ i
      ((D.twistTuple hX hη (.inr ((⟨ρ, hρ⟩, k), l))).1 i) :=
    D.eq_spiral_start hX hη hk hrange hx
  have hu : torusParam (fractionalFamily F δ) y.1 F.μ =
      strandParam a₀ δ₀ q (n + q * m) (q * a + t % q) 0 := by
    rw [congrArg (torusParam (fractionalFamily F δ)) hy,
      torusParam_mk D.second.isCurveFamily_family,
      spiralCorner, update_self, hk,
      add_comm ((q : ℤ) * a), mul_comm (q : ℤ) a, D.second.strandParam_add_mul]
  have hmid : ∀ s : ℝ, |s| ≤ 1 / 4 → s ≠ 0 → (∀ i, F.band F.μ (F.s₀, s) ∉ range (F.lower i)) ∧
      (∀ i, F.band F.μ (F.s₀, s) ∉ range (fractionalFamily F δ i)) ∧
      ∀ i, F.band F.μ (F.s₀, s) ∉ range (F.core i) := fun s hs h0 =>
    ⟨fun i h => D.segment_notMem hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩))),
      fun i h => D.segment_notMem hs (Or.inr (mem_iUnion.2 ⟨i, h⟩)),
      fun i h => F.notMem_core (hs.trans_lt (by norm_num)) h0 (mem_iUnion.2 ⟨i, h⟩)⟩
  obtain ⟨hw₁, hw₂, hw₃⟩ := hmid (-(1 / 4)) (by norm_num) (by norm_num)
  obtain ⟨hz₁, hz₂, hz₃⟩ := hmid (1 / 4) (by norm_num) (by norm_num)
  have hpo := WindingFrame.far_mem_outside hfar hHK hpQ
  have hA : j / q - (a : ℤ) = t / q - F.coreGrading Hb v.1 := by
    rw [hjd, generatorStrand_ediv hq]
    ring
  -- the values of a class with a triangle and the selected difference
  have hvals : ∀ (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ))
        (torus (range ∘ F.core)) x.1 y.1 v.1) (nw nz : ℤ),
      (triangleModuli 𝓘(ℝ, Fin (t₀ + 1) → ℂ) J ψ).Nonempty →
      IsTriangleMultiplicity F.wPoint ψ nw →
      IsTriangleMultiplicity F.zPoint ψ nz → nz - nw = t / q - F.coreGrading Hb v.1 →
      (nw = ((F.coreGrading Hb v.1 - t / q).toNat : ℤ) ↔
        IsWFreeTriangle (fun _ : Fin 1 => p) ψ) := by
    rintro ψ nw nz ⟨u, hu'⟩ hnw hnz hsel
    obtain ⟨f, hfd, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ (i := 0) (j := 2)
      (l := 3) hfam hu'
    have hfm : HS.IsTriangleMultiplicities F.lower (fractionalFamily F δ) F.core ψ f :=
      fun w h1 h2 h3 => (hf w (fun h => (mem_iUnion.1 h).elim h1)
        (fun h => (mem_iUnion.1 h).elim h2)
        (fun h => (mem_iUnion.1 h).elim h3) _).2 rfl
    have ew : f F.wPoint = nw :=
      (existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ).unique (hfm _ hw₁ hw₂ hw₃) hnw
    have ez : f F.zPoint = nz :=
      (existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ).unique (hfm _ hz₁ hz₂ hz₃) hnz
    obtain ⟨J', hJ', hlevel⟩ := D.second.triangle_level D.isMiddleCluster hx₀ hM hHw hρ
      (hθ.trans (by norm_num)) hlev hxmk y.2 hu v.2 hfm (hcut 0)
    have hN : n + (q : ℤ) * m ≠ 0 := by
      have := abs_lt.1 D.slope_lt
      omega
    obtain rfl : J' = 0 := by
      have h0 : (n + (q : ℤ) * m) * J' = 0 := by linarith
      exact (mul_eq_zero.1 h0).resolve_left hN
    have hsd : IsSelectedDomain F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ ρ j θ
        (SymmetricProductSpace.mk fun i => F.core i (ρ i)) f :=
      ⟨hρ, hθ.le, hlev, ⟨y.1, y.2.1, by rw [hjk, ← hk]; exact hu, hxmk ▸ hvmk ▸ hfd⟩, hnn, 0,
        hcut 0, hJ'⟩
    have hfp : IsTriangleMultiplicity p ψ (f p) := hfm p
      (fun i h => hpo.1.2 (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
      (fun i h => hpδ (mem_iUnion.2 ⟨i, h⟩))
      (fun i h => hpo.1.2 (Or.inr (mem_iUnion.2 ⟨i, h⟩)))
    constructor
    · intro e
      obtain ⟨-, -, h0⟩ := D.self_values hx₀ hfar hHK hwQ hzQ hpQ hpδ hadmw hadmz hadmp hj0 hj1 hsd
        (by omega)
      exact (D.quadruple p hp).isWFreeTriangle_of_zero (i := 0) (j := 2) (l := 3) fun _ => h0 ▸ hfp
    · intro hfree
      have h0 : f p = 0 := ((hfree ⟨0, Nat.one_pos⟩ (f p)).1 hfp)
      obtain ⟨h1, -, -⟩ := D.self_values hx₀ hfar hHK hwQ hzQ hpQ hpδ hadmw hadmz hadmp hj0 hj1 hsd
        (Or.inr (Or.inr h0))
      omega
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun s => ⟨s.1.1.2.1, s.1.1.1.1, ?_, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex ((D.quadruple p hp).isCurveFamily_curve 0)
      ((D.quadruple p hp).isCurveFamily_curve 2) ((D.quadruple p hp).isCurveFamily_curve 3)
      ((D.quadruple p hp).transverse 0 2 (by decide))
      ((D.quadruple p hp).transverse 2 3 (by decide))
      ((D.quadruple p hp).transverse 0 3 (by decide)) s.1.1.1.1).unique hμ s.1.1.1.2,
      fun hμ => hμ ▸ s.1.1.1.2⟩, s.1.1.2.2⟩) ⟨?_, ?_⟩)
  · obtain ⟨⟨⟨⟨ψ, hψ⟩, u⟩, hsel⟩, hmult⟩ := s
    obtain ⟨k', l', hk', hl', hkl⟩ := hsel
    exact (hvals ψ k' l' ⟨_, u.2⟩ hk' hl' hkl).1
      ((existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ).unique hk' hmult)
  · rintro ⟨⟨⟨⟨ψ, hψ⟩, u, hu⟩, h1⟩, h2⟩ ⟨⟨⟨⟨ψ', hψ'⟩, u', hu'⟩, h1'⟩, h2'⟩ h
    obtain rfl : u = u' := congrArg Subtype.val h
    obtain rfl : ψ = ψ' := by
      obtain ⟨_, e, -⟩ := hu
      obtain ⟨_, e', -⟩ := hu'
      exact e.symm.trans e'
    rfl
  · rintro ⟨u, ψ, hfree, hμ, hu'⟩
    obtain ⟨nw, hnw, -⟩ := existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ
    obtain ⟨nz, hnz, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ
    have hlab := (spiral_label D hρ k l p hp hfarBand hrig hX hη hxs hy hvmk Δ hfam hfree hu'
      hnw hnz).1
    have hval : (((l + (a : ZMod m)).val : ℕ) : ℤ) = j / q := by
      rw [hld, show ((j / q - a : ℤ) : ZMod m) + (a : ZMod m) = ((j / q : ℤ) : ZMod m) by
        push_cast; ring, ZMod.val_intCast, Int.emod_eq_of_lt
          (Int.ediv_nonneg hj0 (by omega)) ((Int.ediv_lt_iff_lt_mul (by omega)).2 (by linarith))]
    have hsel : nz - nw = t / q - F.coreGrading Hb v.1 := by omega
    have e := (hvals ψ nw nz ⟨u, hu'⟩ hnw hnz hsel).2 hfree
    exact ⟨⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, u, hu'⟩, ⟨nw, nz, hnw, hnz, hsel⟩⟩, e ▸ hnw⟩, rfl⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
