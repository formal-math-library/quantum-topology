/-
The torus bundle of the obstructions of the maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.JoinDualityAction
import Canon.Lemmas.GromovWitten.FixedMaps.JoinLimits
import Canon.Lemmas.GromovWitten.FixedMaps.LocusAlgebra

/-!
# The obstructions of the maps with discs as a torus bundle

Let `u : (Σ, ∂Σ) → (X, L)` be a map to the resolved conifold and the brane of a torus knot that
consists of a closed stable map `f` and of invariant discs.  By Serre duality the obstructions
`H¹(Σ)` are given by a functional on differentials on the closed part and by the obstructions of the
discs.  The discs add one plane for each of some speeds with which the circle turns it.  So the
obstructions form a torus bundle.

## Main results

* `GromovWitten.FixedMaps.exists_equiv_discH1Generator`: the obstructions of a disc, with the
  circle.
* `GromovWitten.FixedMaps.hasRealFibres_joinObstructions`: the obstructions of the maps with discs.
-/

open Complex Filter Topology GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

/-- **The obstructions of a disc** are given by a complex number for each of the weights of the
circle. -/
theorem exists_equiv_discH1Generator {P Q μ : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : 0 < μ) (ε : ℝ) :
    ∃ L : discH1 P Q ε μ ≃ₗ[ℝ] (Finset.Ioo (max (P * μ) (Q * μ)) ((P + Q) * μ) → ℂ),
      ∀ v, L (discH1Generator hP hQ ε hμ v) = fun k => k * I * L v k := by
  obtain ⟨κ₀, κ₁, L, hL⟩ := exists_equiv_discH1_mk hP hQ hμ ε
  refine ⟨L, fun v => funext fun j => ?_⟩
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  refine (hL _ j).trans ((obstruction_discGenerator κ₀ κ₁ _ s).trans (congrArg₂ _ ?_ (hL s j).symm))
  rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]

/-- Vectors converge if and only if all linear forms on them do so. -/
theorem tendsto_dual_iff {V κ : Type*} [AddCommGroup V] [Module ℝ V] [Finite κ]
    (L : V ≃ₗ[ℝ] (κ → ℂ)) {v : ℕ → V} {v₀ : V} :
    (∀ f : Module.Dual ℝ V, Tendsto (fun k => f (v k)) atTop (𝓝 (f v₀))) ↔
      ∀ i, Tendsto (fun k => L (v k) i) atTop (𝓝 (L v₀ i)) := by
  have := Module.Finite.equiv L.symm
  refine ⟨fun hv i => tendsto_apply_of_forall_dual (f := fun _ => LinearMap.proj i ∘ₗ L.toLinearMap)
    (fun _ => tendsto_const_nhds) hv, fun hv f => ?_⟩
  have h1 (w : V) : (f ∘ₗ L.symm.toLinearMap) (L w) = f w := congrArg f (L.symm_apply_apply w)
  exact h1 v₀ ▸ (((f ∘ₗ L.symm.toLinearMap).continuous_of_finiteDimensional.tendsto _).comp
    (tendsto_pi_nhds.2 hv)).congr fun k => h1 (v k)

variable {P Q g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {μ : Fin h → ℕ} (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (ε : ℝ)

/-- **Serre duality respects the circle.** -/
theorem joinClasses.duality_generator {A : AssembledMap Γ m}
    {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}
    (hF : ∀ j : Fin h, A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
      β j s - centreValue P Q (μ j) s ∈ centreLine P Q)
    (h2 : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, β j s = 0)
    (h3 : ∀ j s i, β j (discGenerator P Q (μ j) s) i = discWeight P Q (μ j) i * I * β j s i)
    (hV : ∀ v ∈ centreLine P Q, (fun i => braneWeights P Q 1 i.rev * v i) ∈ centreLine P Q)
    (x : joinClasses A.map P Q ε μ) :
    joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 (joinClassesGenerator hP hQ hμ ε A x) =
      (I • (NaturalRepresentation.centredObstructions Γ m (-(P + Q)) (braneWeights P Q 1) _
          hV).action A (joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).1,
        fun j => (μ j : ℝ)⁻¹ • discH1Generator hP hQ ε (hμ j)
          ((joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).2 j)) := by
  have C := Classical.arbitrary (NodeCover A.map)
  rw [joinClasses.duality_eq (F := A.map) hP hQ hμ hF h1 h2 C x]
  exact (joinClasses.duality_eq (F := A.map) hP hQ hμ hF h1 h2 C _).trans
    (joinDuality_generator C hP hQ hμ hF h1 h2 h3 hV (x.1 C))

/-- **The obstructions of the maps with discs form a torus bundle**: the sum of that of the
obstructions to deformations of the closed part with values in a line at the discs, and of planes of
the weights `max P Q < k / μ_j < P + Q` for the discs. -/
theorem hasRealFibres_joinObstructions
    {hV : ∀ v ∈ centreLine P Q, (fun i => braneWeights P Q 1 i.rev * v i) ∈ centreLine P Q}
    {W : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)}
    (hW : W.HasFibres (.centredObstructions Γ m (-(P + Q)) (braneWeights P Q 1)
      (centreLine P Q) hV)) (hw : ∀ i, (W.weight i).im = 0) :
    (W.sum (discObstructionLines Γ m μ P Q)).HasRealFibres (.joinObstructions hP hQ hμ ε) := by
  choose β h1 h2 _ h3 using fun j => exists_centreClass hP hQ (hμ j) ε
  choose L hL using fun j => exists_equiv_discH1Generator hP hQ (hμ j) ε
  have h4 : (discObstructionLines Γ m μ P Q).HasRealFibres (.pi fun j => .pi
      fun k : Finset.Ioo (max (P * μ j) (Q * μ j)) ((P + Q) * μ j) =>
        (NaturalRepresentation.line Γ m ((k : ℕ) / (μ j : ℂ))).toReal) :=
    .pi fun j => .pi fun k => (TorusBundle.hasFibres_line Γ m _ _).toReal fun _ =>
      (Complex.div_natCast_im _ _).trans (by rw [Complex.natCast_im, zero_div])
  have hL' (j) (v : discH1 P Q ε (μ j)) (k) : L j ((μ j : ℝ)⁻¹ • discH1Generator hP hQ ε (hμ j) v)
      k = I * ((k : ℕ) / (μ j : ℂ) * L j v k) := by
    rw [map_smul, hL, Pi.smul_apply, real_smul, ofReal_inv, ofReal_natCast]
    ring
  have hF (A : AssembledMap Γ m) (j : Fin h) :
      A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ) := A.toFun_discMarks ⟨j, rfl⟩
  refine ((hW.toReal hw).sum h4).congr (fun A =>
    (joinClasses.duality (F := A.map) hP hQ hμ (hF A) h1 h2).trans
      ((LinearEquiv.refl ℝ _).prodCongr (.piCongrRight L))) (fun A x => ?_) (fun I x => ?_)
      fun {A D φ} H x x₀ => ?_
  · have h5 := joinClasses.duality_generator hP hQ hμ ε (hF A) h1 h2 h3 hV x
    refine Prod.ext (congrArg Prod.fst h5 :) (funext₂ fun j k => ?_)
    exact (congrFun (congrArg (L j) (congrFun (congrArg Prod.snd h5) j)) k).trans (hL' j _ k)
  · have h5 := joinClasses.duality_pullClasses hP hQ hμ h1 h2 I (t := -(P + Q)) hV (hF _)
      (hF _) x
    exact Prod.ext (congrArg Prod.fst h5 :)
      (funext fun j => congrArg (L j) (congrFun (congrArg Prod.snd h5) j) :)
  · exact (tendsTo_joinObstructions_iff h1 h2 hP hQ hμ H (t := -(P + Q)) hV hF x x₀).trans
      (and_congr Iff.rfl (forall_congr' fun j => tendsto_dual_iff (L j)))

end GromovWitten.FixedMaps
