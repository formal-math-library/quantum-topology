/-
The slam-dunk on the level of a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.ExchangeCancel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.TubeLinks
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.Relevel
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain.Steps
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# The slam-dunk on levels

Let a diagram read on a node have a model in which a dotted circle is the meridian circle of a
framed circle in a tube `T` of the latter.  The surgery on the dotted circles is also the surgery
which has the second circle of `T` in place of the meridian, by a map which is the same off `T`.
In it the framed circle is isotopic to the meridian circle of the second circle, so the node has
the handles of a node on which a split circle with a meridian is read.

## Main results

* `HandleCalculus.exists_exchange_slamDunk`: the two gluings of one surgery.
* `HandleCalculus.exists_node_standardPair`: the node with a split circle and a meridian of it.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff ComplexConjugate
open Canon (SpatialFramedLink ClosedOrientedManifold IsTubeSystem SphereThree toSphereThree
  IsSurgeryExchange exchangeCircles unitPoint)
open Canon.Link (tubeCover onSolidTorus)
open Canon.SolidTorus (coverManifoldOrientation)
open Canon.BorromeanTubes (squeeze)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The exchange of circles on the universal cover of the solid torus. -/
theorem exchangeCircles_tubeCover (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    exchangeCircles (tubeCover (t, (r : ℂ) * unitPoint u)) =
      tubeCover (u, (r : ℂ) * unitPoint t) := by
  refine Prod.ext ?_ ?_
  · show Circle.exp ((r : ℂ) * unitPoint u).arg = Circle.exp (2 * Real.pi * u)
    rw [Complex.arg_real_mul _ hr, unitPoint, Circle.exp_arg]
  · show (‖(r : ℂ) * unitPoint u‖ : ℂ) * (Circle.exp (2 * Real.pi * t) : ℂ) =
      (r : ℂ) * unitPoint t
    rw [norm_mul, Complex.norm_real, unitPoint, unitPoint, Circle.norm_coe, mul_one,
      Real.norm_eq_abs, abs_of_pos hr]

variable {k : ℕ} {τ : Fin k → ℝ × ℂ → E3} {T : ℝ × ℂ → E3}

/-- Tubes in the sphere, with one more. -/
theorem toSphereThree_append (A : ℝ × ℂ → E3) :
    (fun i p => toSphereThree ((Fin.append τ fun _ : Fin 1 => A) i p)) =
      Fin.append (fun i p => toSphereThree (τ i p)) fun _ : Fin 1 => toSphereThree ∘ A := by
  funext i
  induction i using Fin.addCases <;> simp [Function.comp_def]

/-- **The slam-dunk of two gluings.** The surgery on tubes with the meridian ring of a tube apart
from them is a surgery on the tubes with the second ring, by a map which agrees off the tube, and
the squeezed tube is read through both. -/
theorem exists_exchange_slamDunk (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hpos : ∀ p, Canon.PreservesOrientationAt coverManifoldOrientation
      (Canon.ManifoldOrientation.sphere 3) (toSphereThree ∘ T) p)
    (hA : IsTubeSystem (Fin.append τ fun _ : Fin 1 => meridianRing T))
    (hd : ∀ i p q, τ i p ≠ T q) :
    ∃ (Y : ClosedOrientedManifold 3) (φ χ : SphereThree → Y.carrier)
      (σ₀ σ₁ : Fin (k + 1) → ℝ × ℂ → Y.carrier),
      IsSurgeryExchange (Canon.ManifoldOrientation.sphere 3) Y.orientation
        (fun i p => toSphereThree ((Fin.append τ fun _ : Fin 1 => meridianRing T) i p)) σ₀ φ ∧
      IsSurgeryExchange (Canon.ManifoldOrientation.sphere 3) Y.orientation
        (fun i p => toSphereThree ((Fin.append τ fun _ : Fin 1 => splitRing T) i p)) σ₁ χ ∧
      (∀ x ∉ range T, χ (toSphereThree x) = φ (toSphereThree x)) ∧
      ∀ (t : ℝ) (x : ℂ), x ≠ 0 → φ (toSphereThree (T (t, squeeze (1 / 4) x))) =
        χ (toSphereThree (onSolidTorus (splitRing T) (exchangeCircles (tubeCover (t, x))))) := by
  obtain ⟨Y, σ, φ, g⟩ : ∃ (Y : ClosedOrientedManifold 3)
      (σ : Fin (k + 1) → ℝ × ℂ → Y.carrier) (φ : SphereThree → Y.carrier),
      IsSurgeryExchange (Canon.ManifoldOrientation.sphere 3) Y.orientation
        (fun i p => toSphereThree ((Fin.append τ fun _ : Fin 1 => meridianRing T) i p)) σ φ :=
    hA.isOpenTubeFamily.isTubeSystem_toSphereThree.exists_isSurgeryExchange _
  have hTs : IsTubeSystem fun _ : Fin 1 => toSphereThree ∘ T :=
    hT.isOpenTubeFamily.isTubeSystem_toSphereThree
  set Φ : Circle × ℂ → SphereThree := onSolidTorus (toSphereThree ∘ T)
  have hΦ : Canon.IsOrientedTube (Canon.ManifoldOrientation.sphere 3) (Canon.coreCircle Φ) Φ :=
    hTs.isOrientedTube_onSolidTorus (i := 0) hpos
  obtain ⟨R, ψ, gs, hfix⟩ := Canon.SlamDunk.exists_isFramedSurgeryGluing hΦ
  -- the four tubes of the slam-dunk
  set β : ℝ × ℂ → SphereThree := fun p => toSphereThree (T (p.1, squeeze (1 / 4) p.2))
  set α : ℝ × ℂ → SphereThree := toSphereThree ∘ meridianRing T
  set β' : ℝ × ℂ → SphereThree := toSphereThree ∘ splitRing T
  set α' : ℝ × ℂ → SphereThree := Φ ∘ Canon.SlamDunk.newTube true ∘ tubeCover
  have s : IsSurgeryExchange (Canon.ManifoldOrientation.sphere 3)
      (Canon.ManifoldOrientation.sphere 3) ![β, α] ![β', α'] ψ := by
    have h := (gs.reindex finTwoEquiv).isSurgeryExchange
    convert h using 1
    · funext i
      fin_cases i
      · funext p
        exact congrArg toSphereThree
          (Canon.Link.onSolidTorus_tubeCover (hT.periodic 0) (p.1, squeeze (1 / 4) p.2)).symm
      · rfl
    · funext i
      fin_cases i <;> rfl
  have hout : ∀ x ∉ range T, ψ (toSphereThree x) = toSphereThree x := fun x hx =>
    hfix _ fun ⟨q, _, e⟩ => hx ⟨_, Canon.toSphereThree_injective e⟩
  have hoff : ∀ x ∉ range T, toSphereThree x ∉ Canon.tubeCores ![β, α] := fun x hx hm => by
    rcases HandleCalculus.mem_tubeCores_pair.1 hm with ⟨t, e⟩ | ⟨t, e⟩
    · exact hx ⟨_, Canon.toSphereThree_injective e⟩
    · exact hx (Canon.toSphereThree_injective e ▸ meridianRing_mem_range _)
  rw [toSphereThree_append (meridianRing T)] at g
  rw [← Fin.append_castAdd_natAdd (f := σ)] at g
  have hγ : (fun j : Fin 1 => σ (Fin.natAdd k j)) = fun _ => σ (Fin.natAdd k 0) :=
    funext fun j => by rw [Subsingleton.elim j 0]
  rw [hγ] at g
  have : Nonempty (Canon.UnitSphere 3) := ⟨toSphereThree 0⟩
  obtain ⟨χ, gχ, hχ⟩ := s.exists_cancel g fun i p q e =>
    hd i p _ (Canon.toSphereThree_injective e)
  refine ⟨Y, φ, χ, _, Fin.append (fun i => σ (Fin.castAdd 1 i)) fun _ : Fin 1 => φ ∘ β,
    by rw [toSphereThree_append (meridianRing T)]; exact g, ?_, fun x hx => ?_,
    fun t x hx => ?_⟩
  · rw [toSphereThree_append (splitRing T)]
    rwa [show (fun i => ψ ∘ fun p => toSphereThree (τ i p)) = fun i p => toSphereThree (τ i p)
      from funext fun i => funext fun p => hout _ fun ⟨q, e⟩ => hd i p q e.symm] at gχ
  · rw [← hχ _ (hoff x hx), hout x hx]
  · obtain ⟨r, u, hr, rfl⟩ := Canon.exists_eq_mul_unitPoint hx
    have h := gχ.exchange (Fin.natAdd k 0) t u r hr
    simp only [Fin.append_right] at h
    rw [exchangeCircles_tubeCover t u hr,
      Canon.Link.onSolidTorus_tubeCover ((isTubeSystem_splitRing hT).periodic 0)]
    exact h

/-- A tube with its discs carried by an injective local diffeomorphism of the plane. -/
theorem isTubeSystem_comp_disc (hT : IsTubeSystem fun _ : Fin 1 => T) {f : ℂ → ℂ}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (hi : Injective f) :
    IsTubeSystem fun _ : Fin 1 => fun p : ℝ × ℂ => T (p.1, f p.2) := by
  have h := hT.comp_solidTorus (f := fun q : Circle × ℂ => (q.1, f q.2))
    (fun q => Canon.SlamDunk.isLocalDiffeomorphAt_prod
      (Canon.SlamDunk.isLocalDiffeomorphAt_circle_id _) (hf _))
    fun p q e => Prod.ext (congrArg Prod.fst e :) (hi (congrArg Prod.snd e :))
  rwa [show (fun _ : Fin 1 => onSolidTorus T ∘ (fun q : Circle × ℂ => (q.1, f q.2)) ∘ tubeCover) =
    fun _ : Fin 1 => fun p : ℝ × ℂ => T (p.1, f p.2) from funext fun _ => funext fun p =>
      Canon.Link.onSolidTorus_tubeCover (hT.periodic 0) (p.1, f p.2)] at h

/-- The discs of the moving tube: squeezed, reflected and translated by `u` inside the tube. -/
def slideDisc (u : ℝ) (w : ℂ) : ℂ := squeeze (1 / 4) (u + squeeze (1 / 4) (conj w))

/-- The moving discs are embedded. -/
theorem isLocalDiffeomorph_slideDisc (u : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (slideDisc u) := fun w =>
  have hs : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze (1 / 4)) :=
    Canon.BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num)
  (((Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph w).comp _ _ (hs _)).comp _ _
    ((Canon.SlamDunk.translation (u : ℂ)).isLocalDiffeomorph _)).comp _ _ (hs _)

/-- The moving discs are injective. -/
theorem injective_slideDisc (u : ℝ) : Injective (slideDisc u) := fun _ _ e =>
  (starRingEnd ℂ).injective (Canon.SlamDunk.injective_squeeze
    (add_left_cancel (Canon.SlamDunk.injective_squeeze e)))

/-- The moving discs are smooth in both variables. -/
theorem contDiff_slideDisc : ContDiff ℝ ∞ fun q : ℝ × ℂ => slideDisc q.1 q.2 := by
  have hs : ContDiff ℝ ∞ (squeeze (1 / 4)) := contMDiff_iff_contDiff.1
    (Canon.BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num : (1 / 4 : ℝ) ≠ 0)).contMDiff
  exact hs.comp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
    (hs.comp (Complex.conjCLE.contDiff.comp contDiff_snd)))

/-- The squeeze of the plane is the one of the tubes. -/
theorem squeeze_eq_squeeze (w : ℂ) : squeeze (1 / 4) w = Canon.squeeze (1 / 4) w := by
  rw [Canon.squeeze_eq (by norm_num), squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]

/-- At the start the moving discs shrink the real direction sixteen times. -/
theorem hasDerivAt_slideDisc :
    HasDerivAt (fun x : ℝ => slideDisc 0 (x : ℂ)) ((1 / 16 : ℝ) : ℂ) 0 := by
  have h : HasDerivAt (fun x : ℝ => Canon.squeeze (1 / 4) (x : ℂ)) ((1 / 4 : ℝ) : ℂ) 0 :=
    Canon.hasDerivAt_squeeze_ofReal (by norm_num)
  have hre : HasDerivAt (fun x : ℝ => (Canon.squeeze (1 / 4) (x : ℂ)).re) (1 / 4) 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have h0 : (Canon.squeeze (1 / 4) ((0 : ℝ) : ℂ)).re = 0 := by simp [Canon.squeeze_zero]
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h hre h0.symm
  rw [show ((1 / 4 : ℝ) • ((1 / 4 : ℝ) : ℂ)) = ((1 / 16 : ℝ) : ℂ) by
    rw [Complex.real_smul, ← Complex.ofReal_mul]; norm_num] at h2
  refine h2.congr_of_eventuallyEq (.of_forall fun x => ?_)
  show slideDisc 0 (x : ℂ) = Canon.squeeze (1 / 4) ((Canon.squeeze (1 / 4) (x : ℂ)).re : ℂ)
  rw [slideDisc, squeeze_eq_squeeze, squeeze_eq_squeeze, Complex.ofReal_zero, zero_add,
    Complex.conj_ofReal]
  congr 1
  rw [Canon.squeeze_eq (by norm_num)]
  apply Complex.ext <;> simp [Complex.real_smul]

/-- The moving tubes miss the meridian ring. -/
theorem slideDisc_ne (hT : IsTubeSystem fun _ : Fin 1 => T) (u t : ℝ) (p : ℝ × ℂ) :
    T (p.1, slideDisc u p.2) ≠ meridianRing T (t, 0) := fun e => by
  rw [meridianRing, IsTubeSystem.pairTube_core] at e
  have h := congrArg norm (hT.eq_imp 0 0 _ _ e).2.1
  rw [unitPoint, Circle.norm_coe] at h
  linarith [h ▸ Canon.SlamDunk.norm_squeeze ((u : ℂ) + squeeze (1 / 4) (conj p.2))]

variable {l : ℕ} {σ : Fin l → ℝ × ℂ → E3}

/-- The tubes `σ` with the tube moving from the core of `T` to a circle beside it. -/
def slidingTubes (σ : Fin l → ℝ × ℂ → E3) (T : ℝ × ℂ → E3) (u : ℝ) : Fin (l + 1) → ℝ × ℂ → E3 :=
  Fin.append σ fun _ : Fin 1 => fun p : ℝ × ℂ => T (p.1, slideDisc u p.2)

/-- The moving tubes are tubes. -/
theorem isTubeSystem_slidingTubes (hT : IsTubeSystem fun _ : Fin 1 => T) (hσ : IsTubeSystem σ)
    (hσT : ∀ i p q, σ i p ≠ T q) (u : ℝ) : IsTubeSystem (slidingTubes σ T u) :=
  hσ.append (isTubeSystem_comp_disc hT (isLocalDiffeomorph_slideDisc u) (injective_slideDisc u))
    fun i _ => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨_, hr⟩ => hσT i p _ (hp.trans hr.symm)

/-- The moving tubes are smooth in the time as well. -/
theorem contDiff_slidingTubes (hT : IsTubeSystem fun _ : Fin 1 => T) (hσ : IsTubeSystem σ)
    (i : Fin (l + 1)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => slidingTubes σ T q.1 i (q.2.1 / (2 * Real.pi), q.2.2) := by
  induction i using Fin.addCases with
  | left a =>
    simp only [slidingTubes, Fin.append_left]
    exact (hσ.contDiff a).comp (by fun_prop)
  | right a =>
    simp only [slidingTubes, Fin.append_right]
    have h₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1 / (2 * Real.pi), slideDisc q.1 q.2.2) :=
      ((contDiff_fst.comp contDiff_snd).div_const _).prodMk
        (contDiff_slideDisc.comp (f := fun q : ℝ × ℝ × ℂ => (q.1, q.2.2))
          (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)))
    exact (hT.contDiff 0).comp h₁

/-- The moving tubes miss the dotted circles. -/
theorem slidingTubes_mem (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hA : IsTubeSystem (Fin.append τ fun _ : Fin 1 => meridianRing T))
    (hτT : ∀ i p q, τ i p ≠ T q) (hσT : ∀ i p q, σ i p ≠ T q)
    (hτσ : ∀ i l p q, τ i p ≠ σ l q) (u : ℝ) (i : Fin (l + 1)) (p : ℝ × ℂ) :
    slidingTubes σ T u i p ∈ (tubesLink hA).toLink.imageᶜ := fun hm => by
  obtain ⟨a, t, e⟩ := mem_iUnion.1 hm
  revert e
  show ((Fin.append τ fun _ : Fin 1 => meridianRing T) a) (t, 0) = slidingTubes σ T u i p → False
  induction a using Fin.addCases <;> induction i using Fin.addCases <;>
    simp only [slidingTubes, Fin.append_left, Fin.append_right] <;> intro e
  exacts [hτσ _ _ _ _ e, hτT _ _ _ e, hσT _ _ _ e.symm, slideDisc_ne hT u t p e.symm]

/-- A tube through the meridian ring of the second ring misses the dotted circles after the
slam-dunk. -/
theorem lastTubes_mem (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hτT : ∀ i p q, τ i p ≠ T q) (hσT : ∀ i p q, σ i p ≠ T q)
    (hτσ : ∀ i l p q, τ i p ≠ σ l q) (i : Fin (l + 1)) (p : ℝ × ℂ) :
    (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)) i p ∈
      (tubesLink hA').toLink.imageᶜ := fun hm => by
  obtain ⟨a, t, e⟩ := mem_iUnion.1 hm
  revert e
  show ((Fin.append τ fun _ : Fin 1 => splitRing T) a) (t, 0) = _ → False
  induction a using Fin.addCases <;> induction i using Fin.addCases <;>
    simp only [Fin.append_left, Fin.append_right] <;> intro e
  · exact hτσ _ _ _ _ e
  · obtain ⟨r, hr⟩ := splitRing_mem_range (T := T) _
    exact hτT _ _ r (e.trans hr.symm)
  · obtain ⟨r, hr⟩ := splitRing_mem_range (T := T) (t, (0 : ℂ))
    exact hσT _ _ r (e.symm.trans hr.symm)
  · rw [meridianRing, comp_apply, comp_apply, onSolidTorus] at e
    have h2 := ((isTubeSystem_splitRing hT).eq_imp 0 0 _ _ e).2.1
    exact Canon.exchangeCircles_snd_ne_zero (Canon.SlamDunk.one_add_squeeze_ne_zero _) h2.symm

/-- The factors of the framings at the start. -/
def slideFactor (l : ℕ) : Fin (l + 1) → ℝ :=
  Fin.append (fun _ => 1) fun _ : Fin 1 => 1 / 16

/-- At the start the moving tubes have the cores of the given tubes, framed by positive multiples
of their framings. -/
theorem slidingTubes_start (hT : IsTubeSystem fun _ : Fin 1 => T) (hσ : IsTubeSystem σ)
    (hσT : ∀ i p q, σ i p ≠ T q) (hB : IsTubeSystem (Fin.append σ fun _ : Fin 1 => T))
    (i : Fin (l + 1)) (t : ℝ) :
    (tubesLink (isTubeSystem_slidingTubes hT hσ hσT 0)).curve i t = (tubesLink hB).curve i t ∧
      (tubesLink (isTubeSystem_slidingTubes hT hσ hσT 0)).framing i t =
        slideFactor l i • (tubesLink hB).framing i t ∧ 0 < slideFactor l i := by
  show slidingTubes σ T 0 i (t, 0) = (Fin.append σ fun _ : Fin 1 => T) i (t, 0) ∧
    fderiv ℝ (slidingTubes σ T 0 i) (t, 0) (0, 1) =
      slideFactor l i • fderiv ℝ ((Fin.append σ fun _ : Fin 1 => T) i) (t, 0) (0, 1) ∧ _
  induction i using Fin.addCases with
  | left i => simp [slidingTubes, slideFactor]
  | right i =>
    simp only [slidingTubes, slideFactor, Fin.append_right]
    refine ⟨by simp [slideDisc, Canon.BorromeanTubes.squeeze_zero], ?_, by norm_num⟩
    have h1 := ((isTubeSystem_comp_disc hT (isLocalDiffeomorph_slideDisc 0)
      (injective_slideDisc 0)).contDiff 0).differentiable (by simp) (t, (0 : ℂ))
    have h2 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)).ofReal_comp) (by simp)
    have h3 := ((hT.contDiff 0).differentiable (by simp)
      (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) t).prodMk hasDerivAt_slideDisc)
      (by simp [slideDisc, Canon.BorromeanTubes.squeeze_zero])
    refine (h2.unique h3).trans ?_
    rw [show ((0 : ℝ), ((1 / 16 : ℝ) : ℂ)) = (1 / 16 : ℝ) • ((0 : ℝ), (1 : ℂ)) by
      simp [Complex.real_smul], map_smul]

/-- The framed core of a tube depends on the tube alone. -/
theorem coreBand_congr {Y : ClosedOrientedManifold 3} {m n : ℕ}
    {S : Fin m → ℝ × ℂ → Y.carrier} {S' : Fin n → ℝ × ℂ → Y.carrier} {i : Fin m} {i' : Fin n}
    (h : S i = S' i') (t : ℝ) : coreBand S i t = coreBand S' i' t := by
  unfold coreBand
  rw [h]

/-- A smooth family in space over a chart is smooth for the product of the models. -/
theorem contMDiff_chart_comp_triple {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {χ : E3 → Y} {U : Set E3} (hχ : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ x)
    {g : ℝ × ℝ × ℂ → E3} (hg : ContDiff ℝ ∞ g) (hm : ∀ q, g q ∈ U) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞ fun q => χ (g q) := fun q =>
  have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
      fun q : ℝ × ℝ × ℂ => q :=
    contMDiff_fst.prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  ContMDiffAt.comp (g := χ) q (hχ _ (hm q)).contMDiffAt (hg.contMDiff.comp hid).contMDiffAt

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M}
  {D' : KirbyDiagram}

omit [T2Space M] in
/-- A smooth family of tubes in a copy of the level gives nodes with the same handles at its
ends. -/
theorem haveSameHandles_of_tubeFamily {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (hN : N.IsRegular) (hj : IsLevelCopy N o Y j) (S : ℝ → Fin N.count → ℝ × ℂ → Y.carrier)
    (hS : ∀ u, Cerf.IsTubes (S u))
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => S q.1 i q.2) :
    HaveSameHandles (N.withTube fun i p => j (S 0 i p)) (N.withTube fun i p => j (S 1 i p)) :=
  .rel _ _ ⟨hN.withTube (hj.isTubeSystem (hS 0)), hN.withTube (hj.isTubeSystem (hS 1)),
    .inl ⟨rfl, rfl, Equiv.refl _, fun u i p => j (S u i p), fun i => hj.1.comp (hs i),
      fun u => hj.isTubeSystem (hS u), rfl, fun _ => rfl⟩⟩

/-- **The slam-dunk on a node.** When a diagram read on a node has a model in which a dotted
circle is the meridian circle of a framed circle in a tube of the latter, some node with the same
handles reads the second circle of the tube, dotted, with a meridian of it. -/
theorem exists_node_standardPair (hN : N.IsRegular) (hD : IsReading N o D')
    (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hpos : ∀ p, Canon.PreservesOrientationAt coverManifoldOrientation
      (Canon.ManifoldOrientation.sphere 3) (toSphereThree ∘ T) p)
    (hσ : IsTubeSystem σ) (hA : IsTubeSystem (Fin.append τ fun _ : Fin 1 => meridianRing T))
    (hB : IsTubeSystem (Fin.append σ fun _ : Fin 1 => T))
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (hτT : ∀ i p q, τ i p ≠ T q) (hσT : ∀ i p q, σ i p ≠ T q)
    (hτσ : ∀ i l p q, τ i p ≠ σ l q) (h : (tubesLink hA).IsApart (tubesLink hB))
    {q : Fin D'.numComponents ≃ Fin ((tubesLink hA).join (tubesLink hB) h).numComponents}
    (hm : HasModel D'.link ((tubesLink hA).join (tubesLink hB) h) q)
    (hdot : ∀ i, i ∈ D'.dotted ↔ (q i).val < k + 1)
    (h' : (tubesLink hA').IsApart (tubesLink hB'))
    (hlm : (tubesLink hA').linkingMatrix = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h').toLink (pairDots h') Δ) :
    ∃ N₁ : Cerf.Node M, N₁.IsRegular ∧ HaveSameHandles N N₁ ∧
      IsReading N₁ o (pairDiagram h' (framingNumber_eq_zero_of_linkingMatrix hlm) hd) := by
  obtain ⟨Y, φ, χ, σ₀, σ₁, gφ, gχ, hout, hpush⟩ := exists_exchange_slamDunk hT hpos hA hτT
  have g₀ : (tubesLink hA).toLink.IsSurgeryGluing Y.orientation
      (Fin.append τ fun _ : Fin 1 => meridianRing T) φ σ₀ :=
    hA.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange gφ
  have g₁ : (tubesLink hA').toLink.IsSurgeryGluing Y.orientation
      (Fin.append τ fun _ : Fin 1 => splitRing T) χ σ₁ :=
    hA'.isOpenTubeFamily.isSurgeryGluing_of_isSurgeryExchange gχ
  obtain ⟨j, eN, hj, hmain⟩ := hD.exists_relevel hN (KirbyDiagram.isIsotopic_refl D') h hm hdot
    (hasTubeFramings_tubesLink hA) g₀
  have hH := isTubeSystem_slidingTubes hT hσ hσT
  have hHU := slidingTubes_mem hT hA hτT hσT hτσ
  have hχ₀ : ∀ x ∈ (tubesLink hA).toLink.imageᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ toSphereThree) x := fun x hx =>
    isLocalDiffeomorphAt_gluing g₀ hx
  have hS : ∀ u, Cerf.IsTubes fun i => pushTube (φ ∘ toSphereThree) (slidingTubes σ T u) (eN i) :=
    fun u =>
      have h0 := isTubes_pushTube hχ₀ (injOn_gluing g₀) (hH u) (hHU u)
      ⟨fun i => h0.contMDiff _, fun i => h0.periodic _, fun i => h0.mfderiv_bijective _,
        fun i l s t w w' e => ⟨eN.injective (h0.injective _ _ s t w w' e).1,
          (h0.injective _ _ s t w w' e).2⟩⟩
  set S : ℝ → Fin N.count → ℝ × ℂ → Y.carrier := fun u i =>
    pushTube (φ ∘ toSphereThree) (slidingTubes σ T u) (eN i)
  have hst := slidingTubes_start hT hσ hσT hB
  -- the first tubes have the handles of the node
  have h0 := hmain (S 0) (tubesLink (hH 0)).framing
    (fun i => (funext fun t => (hst i t).1) ▸ (tubesLink (hH 0)).isFraming i) (hS 0)
    (fun i => SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking _ i (by
      show Canon.HasPushOffLinking ((tubesLink hB).curve i) ((tubesLink (hH 0)).framing i) _
      rw [show (tubesLink (hH 0)).framing i =
        fun t => slideFactor l i • (tubesLink hB).framing i t from funext fun t => (hst i t).2.1]
      exact ((tubesLink hB).hasPushOffLinking_framingNumber i).smul_pos (hst i 0).2.2))
    fun i t => by
      rw [show (tubesLink hB).curve (eN i) t = (tubesLink (hH 0)).curve (eN i) t from
        (hst _ t).1.symm]
      exact (coreBand_pushTube (hH 0)
        ((hχ₀ _ (hHU 0 (eN i) (t, 0))).mdifferentiableAt (by simp))).symm
  -- the last tubes read through the second gluing
  have hU₁ := lastTubes_mem hT hA' hτT hσT hτσ
  have hlast : ∀ i, S 1 i = pushTube (χ ∘ toSphereThree)
      (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)) (eN i) := fun i => by
    funext p
    show φ (toSphereThree (slidingTubes σ T 1 (eN i) (p.1 / (2 * Real.pi), p.2))) =
      χ (toSphereThree
        ((Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)) (eN i) (_, p.2)))
    generalize eN i = a
    induction a using Fin.addCases with
    | left a =>
      simp only [slidingTubes, Fin.append_left]
      exact (hout _ fun ⟨r, e⟩ => hσT a _ r e.symm).symm
    | right a =>
      simp only [slidingTubes, Fin.append_right, slideDisc, Complex.ofReal_one]
      exact hpush _ _ (Canon.SlamDunk.one_add_squeeze_ne_zero _)
  set N₁ := N.withTube fun i p => j (S 1 i p)
  have hN₁ : N₁.IsRegular := hN.withTube (hj.isTubeSystem (hS 1))
  have hsm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      fun q : ℝ × ℝ × ℂ => S q.1 i q.2 := fun i =>
    contMDiff_chart_comp_triple hχ₀ (contDiff_slidingTubes hT hσ (eN i)) fun q => hHU _ _ _
  refine ⟨N₁, hN₁, .trans _ _ _ h0 (haveSameHandles_of_tubeFamily hN hj S hS hsm), ?_⟩
  -- the reading
  refine isReading_pairDiagram (N := N₁) (T := fun i => coreBand (S 1) i) (F := tubesLink hA')
    (G := tubesLink hB') (e := eN)
    (hj.of_low_eq hN hN₁ rfl rfl) (fun i t => tangentMap_coreBand (hS 1) hj.1 i t)
    ⟨disjoint_left.2 ?_, _, χ, σ₁, hasTubeFramings_tubesLink hA', g₁, fun i t => ?_⟩ hlm h' hd
  · intro x hx hx'
    rw [image_toFramedLink] at hx hx'
    obtain ⟨a, t, rfl⟩ := mem_iUnion.1 hx
    exact hU₁ a (t, 0) hx'
  · refine (coreBand_pushTube hB' ((isLocalDiffeomorphAt_gluing g₁
      (hU₁ (eN i) (t, 0))).mdifferentiableAt (by simp))).symm.trans ?_
    exact coreBand_congr (hlast i).symm t

end HandleCalculus

end
