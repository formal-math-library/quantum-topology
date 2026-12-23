/-
The gauge classes of flat connections with smallest stabiliser as symplectic manifolds.
-/
import Canon.ChernSimons.Classical.PrequantumBundle
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.DescentData
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Moduli
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.Quotient
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.LevelZero
import Canon.Lemmas.Manifold.EuclideanFiniteProduct

/-!
# The symplectic quotient of the space of connections

The flat connections whose stabiliser is as small as possible, modulo gauge transformations, are a
manifold on which the two-form `-2 ∫ ⟨a ∧ b⟩` of the space of connections descends to a closed
two-form, symplectic for a nondegenerate invariant form; and every invariant open part of these
connections has an open part of this manifold as its quotient.  No condition on the lines is
needed: universal data at level zero with zero cochain have lines on which every stabiliser acts
trivially.

## Main results

* `FurtherTheorems.ClassicalChernSimons.exists_symplecticQuotient`
-/

open Bundle MulOpposite Set Topology ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- **The symplectic quotient**: for a gauge-invariant set `T` of flat connections with smallest
stabiliser that is open among all of these, the classes of its members form a manifold on which
classes of smooth families are smooth, with smooth local sections, and to which a two-form of
(3.18) descends as a symplectic form. -/
theorem exists_symplecticQuotient (hξ : IsUniversalPrincipalBundle G ξ) (P : SurfaceBundle I G)
    {pol : LieGroup.InvariantQuadraticForm I G} {w : P.Variation →ₗ[ℝ] P.Variation →ₗ[ℝ] ℝ}
    (hw : IsAtiyahBottForm P pol w) (hnd : IsNondegenerateForm pol) {T : Set P.Connection}
    (hT : ∀ A ∈ T, A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧ P.HasSmallestStabiliser A)
    (hTgauge : ∀ (φ : P.Gauge) A' A, P.IsPullback φ A' A → A ∈ T → A' ∈ T)
    (hTopen : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (γ : V → P.Connection), P.IsSmoothFamily γ →
      (∀ v, (γ v).1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧
        P.HasSmallestStabiliser (γ v)) → IsOpen (γ ⁻¹' T)) :
    ∃ (n : ℕ) (_ : TopologicalSpace (P.GaugeClasses T)) (_ : T2Space (P.GaugeClasses T))
      (_ : SecondCountableTopology (P.GaugeClasses T))
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (P.GaugeClasses T))
      (_ : IsManifold (𝓡 n) ∞ (P.GaugeClasses T))
      (wbar : (m : P.GaugeClasses T) → TangentSpace (𝓡 n) m [⋀^Fin 2]→L[ℝ] ℝ),
      (Manifold.IsSmoothForm (𝓡 n) wbar ∧ Manifold.extDeriv (𝓡 n) wbar = 0 ∧
        ∀ m v, (∀ u, wbar m ![v, u] = 0) → v = 0) ∧
      (∀ m, ∃ (U : Set (P.GaugeClasses T)) (s : P.GaugeClasses T → T), IsOpen U ∧
        m ∈ U ∧ (∀ x ∈ U, SurfaceBundle.GaugeClasses.mk P (s x) = x) ∧
        ContMDiffOn ((𝓡 n).prod P.IQ.tangent) 𝓘(ℝ, E) ∞
          (fun z : P.GaugeClasses T × TangentBundle P.IQ P.bundle.E =>
            @id E ((s z.1).1.1 z.2.1 z.2.2)) (U ×ˢ univ)) ∧
      ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (γ : V → T), P.IsSmoothFamily (fun v => (γ v).1) →
        ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) ∧
        ∀ (v x y : V) (a b : P.Variation), P.HasVariation (fun v => (γ v).1) v x a →
          P.HasVariation (fun v => (γ v).1) v y b →
            wbar (SurfaceBundle.GaugeClasses.mk P (γ v))
              ![mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v x,
                mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v y] =
              w a b := by
  obtain ⟨D, -, hD⟩ := FurtherTheory.ChernSimons.TorusModuli.exists_phaseFree (I := I) hξ
  have hstar : ∀ A, A ∈ flatStar D P ↔ A.1 ∈ P.bundle.flatConnections I P.IQ P.isSmooth ∧
      P.HasSmallestStabiliser A := fun A => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun φ hφ =>
    FurtherTheory.ChernSimons.TorusModuli.actsTrivially hD hφ⟩⟩
  obtain ⟨n, top, ht2, hsc, hch, hman, dπ, hmk, hsec, hdπ, htan⟩ := StarModuli.exists_moduli D P
  -- the form on the classes of all flat connections with smallest stabiliser
  have hw' : IsAtiyahBottForm P pol (-(-w)) := by rwa [neg_neg]
  obtain ⟨wbar, hwsm, hwcl, hwapply, -⟩ := StarModuli.exists_descendedForm
    (StarModuli.descentData hw' (fun _ _ _ ha hb => (hw'.eq_zero_of_isExactVariation ha hb).1)
      (fun _ _ _ h hA => SurfaceBundle.mem_flatStar_of_isPullback h hA) hsec hmk hdπ
      fun A a ha => (htan A).2 a ha)
    (fun _ _ _ _ _ _ ha hb => hw'.contDiff ha hb)
    fun _ _ _ _ _ _ hγ hd v x y z => hw'.cyclic_fderiv_eq_zero hγ hd v x y z
  have hwnd := StarModuli.eq_zero_of_forall_descendedForm
    (fun A a ha h => hw'.isExactVariation_of_forall_eq_zero hnd A.2.1 ha h)
    (fun A => (htan A).1) (fun A a ha => (htan A).2 a ha) hwapply
  -- the classes of the members of `T` are an open part
  let i (A : T) : flatStar D P := ⟨A.1, (hstar A.1).2 (hT A.1 A.2)⟩
  let j : P.GaugeClasses T → StarModuli D P := Quot.map i fun _ _ h => h
  have hj : Function.Injective fun (m : P.GaugeClasses T) (_ : Unit) => j m := by
    rintro ⟨A⟩ ⟨A'⟩ h
    exact Quot.sound (((equivalence_isPullback (D := D) (P := P)).quot_mk_eq_iff (i A) (i A')).1
      (congrFun h ()))
  have hjopen : IsOpen (range fun (m : P.GaugeClasses T) (_ : Unit) => j m) := by
    have h : (range fun (m : P.GaugeClasses T) (_ : Unit) => j m) =
        (fun f : Unit → StarModuli D P => f ()) ⁻¹' range j := by
      ext f
      exact ⟨fun ⟨m, hm⟩ => ⟨m, congrFun hm ()⟩, fun ⟨m, hm⟩ => ⟨m, funext fun _ => hm⟩⟩
    rw [h]
    refine IsOpen.preimage (continuous_apply ()) (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨⟨A⟩, rfl⟩
    obtain ⟨p, hp⟩ := StarModuli.exists_parametrisation hsec (j (Quot.mk _ A))
    have ho := hTopen _ _ p.isSmooth fun v => (hstar _).1 (p.family v).2
    refine Filter.mem_of_superset ((p.contMDiffOn_coord.continuousOn.isOpen_inter_preimage
      p.isOpen_range ho).mem_nhds ⟨hp, ?_⟩) ?_
    · obtain ⟨v, hv⟩ := hp
      obtain ⟨φ, hφ⟩ := ((equivalence_isPullback (D := D) (P := P)).quot_mk_eq_iff (i A)
        (p.family v)).1 hv.symm
      rw [← hv]
      show (p.family (p.coord (StarModuli.mk D P (p.family v)))).1 ∈ T
      rw [p.coord_mk]
      exact hTgauge φ _ _ hφ A.2
    · rintro _ ⟨⟨v, rfl⟩, hv⟩
      exact ⟨SurfaceBundle.GaugeClasses.mk P ⟨(p.family v).1,
        (congrArg (fun u => (p.family u).1) (p.coord_mk v)) ▸ hv⟩, rfl⟩
  let g : P.GaugeClasses T → Unit → StarModuli D P := fun m _ => j m
  let tY : TopologicalSpace (P.GaugeClasses T) := TopologicalSpace.induced g inferInstance
  have hg : IsOpenEmbedding g := ⟨⟨⟨rfl⟩, hj⟩, hjopen⟩
  let L : (Unit → EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.funUnique Unit ℝ _
  let cs := Manifold.FiniteProduct.chartedSpace L hg
  have hjs : ContMDiff (𝓡 n) (𝓡 n) ∞ j := Manifold.FiniteProduct.contMDiff_apply L hg ()
  have hjd : ∀ (m : P.GaugeClasses T) (v : EuclideanSpace ℝ (Fin n)),
      mfderiv (𝓡 n) (𝓡 n) j m v = v := fun m v => Manifold.FiniteProduct.mfderiv_apply L hg m () v
  have hman' : IsManifold (𝓡 n) ∞ (P.GaugeClasses T) := Manifold.FiniteProduct.isManifold L hg
  have hcl : Manifold.extDeriv (𝓡 n) (-wbar) = 0 := by
    rw [show -wbar = (-1 : ℝ) • wbar from (neg_one_smul ℝ wbar).symm, Manifold.extDeriv_smul,
      hwcl, smul_zero]
  have happly : ∀ (m : P.GaugeClasses T) (u v : EuclideanSpace ℝ (Fin n)),
      Manifold.pullback (𝓡 n) (𝓡 n) j (-wbar) m ![u, v] = -wbar (j m) ![u, v] := fun m u v =>
    congrArg (fun f => -wbar (j m) f) (funext fun k => by fin_cases k <;> exact hjd m _)
  refine ⟨n, tY, hg.isEmbedding.t2Space, hg.isInducing.secondCountableTopology, cs, hman',
    Manifold.pullback (𝓡 n) (𝓡 n) j (-wbar), ⟨(hwsm.neg).pullback hjs, ?_, fun m v h =>
      hwnd (j m) v fun u => neg_eq_zero.1 ((happly m v u).symm.trans (h u))⟩, fun m => ?_,
    fun V _ _ _ γ hγ => ?_⟩
  · rw [Manifold.extDeriv_pullback hwsm.neg hjs, hcl]
    rfl
  · obtain ⟨U, s, hU, hm, hs, hsm⟩ := hsec (j m)
    have hsT : ∀ x : P.GaugeClasses T, j x ∈ U → (s (j x)).1 ∈ T := by
      rintro ⟨A⟩ hA
      obtain ⟨φ, hφ⟩ := ((equivalence_isPullback (D := D) (P := P)).quot_mk_eq_iff (i A)
        (s (j (Quot.mk _ A)))).1 (hs _ hA).symm
      exact hTgauge φ _ _ hφ A.2
    classical
    refine ⟨j ⁻¹' U, fun x => if h : j x ∈ U then ⟨(s (j x)).1, hsT x h⟩ else Quot.out x,
      hU.preimage hjs.continuous, hm, fun x hx => ?_, ?_⟩
    · simp only [dif_pos (show j x ∈ U from hx)]
      exact hj (funext fun _ => hs _ hx)
    · refine (hsm.comp (f := fun z : P.GaugeClasses T × TangentBundle P.IQ P.bundle.E =>
        (j z.1, z.2)) ((hjs.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
          fun z hz => ⟨hz.1, mem_univ _⟩).congr fun z hz => ?_
      simp only [dif_pos (show j z.1 ∈ U from hz.1)]
      rfl
  · have hc : ContMDiff 𝓘(ℝ, V) (𝓡 n) ∞ fun v => SurfaceBundle.GaugeClasses.mk P (γ v) :=
      (Manifold.FiniteProduct.contMDiff_iff L hg).2 fun _ => hmk V (fun v => i (γ v)) hγ
    refine ⟨hc, fun v x y a b ha hb => ?_⟩
    have hd : ∀ (x : V) (a : P.Variation), P.HasVariation (fun v => (γ v).1) v x a →
        @id (EuclideanSpace ℝ (Fin n))
          (mfderiv 𝓘(ℝ, V) (𝓡 n) (fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v x) =
        @id (EuclideanSpace ℝ (Fin n)) (dπ (i (γ v)) a) := fun x a ha => by
      refine Eq.trans ?_ (StarModuli.mfderiv_mk hdπ (γ := fun v => i (γ v)) hγ
        (hmk V (fun v => i (γ v)) hγ) ha)
      have h := mfderiv_comp_apply_of_eq (g := j)
        (f := fun v => SurfaceBundle.GaugeClasses.mk P (γ v)) v
        (hjs.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp)) rfl x
      exact (hjd _ _).symm.trans h.symm
    have hflat : ∀ (x : V) (a : P.Variation), P.HasVariation (fun v => (γ v).1) v x a →
        a.1 ∈ P.bundle.flatTangentSpace I P.IQ P.isSmooth (γ v).1.1 := fun x a ha =>
      FurtherTheory.ChernSimons.mem_flatTangentSpace_of_hasVariation hγ
        (fun v => (hT _ (γ v).2).1) ha
    refine (happly _ _ _).trans ((congrArg₂ (fun p q : EuclideanSpace ℝ (Fin n) =>
      -wbar (StarModuli.mk D P (i (γ v))) ![p, q]) (hd x a ha) (hd y b hb)).trans ?_)
    exact (congrArg Neg.neg (hwapply (i (γ v)) a b (hflat x a ha) (hflat y b hb))).trans
      (neg_neg _)

end FurtherTheorems.ClassicalChernSimons
