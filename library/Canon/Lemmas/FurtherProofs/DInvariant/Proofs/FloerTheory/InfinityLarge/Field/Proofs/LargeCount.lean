import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.ClassSum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.GenericFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Field.Proofs.MiddleExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityLarge.Proofs.CountDescent
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Uniform
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MeridianDescent.Proofs.SeifertMap

/-!
# Towers modulo a prime of surgeries on Seifert framed tubes

On a winding diagram of a knot with a Seifert framing in a rational homology sphere `Y`, made a
diagram with analytic data by a complex structure generic for its turns, the classes near the
middle have, over any field, the folded homology of the diagram of `Y`.  So the surgeries with
large coefficient `a` have modulo every prime at least `a - C` times the towers of `Y`.  As these
are equally many in each structure, this is `a` times as many, and the surgery triangles carry
that bound down to every positive coefficient.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_sub_mul_primeCount_le`: the bound up to
  a constant.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.mul_primeCount_le`: the bound for every
  positive coefficient.
-/

open scoped Manifold ContDiff Polynomial Topology

open Set Function Filter Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer Manifold3
  FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame

open FurtherProofs.DInvariant.FloerTheory.InfinityPrime

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory

/-- Complexes of counts that agree along a bijection have the same dimensions. -/
theorem finrank_folded_of_equiv {k G G' : Type*} [Field k] [Finite G] [Finite G'] (e : G ≃ G')
    {c : G → G → ℤ → k} {c' : G' → G' → ℤ → k} (h : ∀ x y n, c' (e x) (e y) n = c x y n) :
    finrank k (LinearMap.ker (foldedDifferential c')) =
        finrank k (LinearMap.ker (foldedDifferential c)) ∧
      finrank k (LinearMap.range (foldedDifferential c')) =
        finrank k (LinearMap.range (foldedDifferential c)) := by
  simpa using LargeSurgery.finrank_folded_sigma (c := c') (cc := fun _ : Unit => c)
    ((Equiv.uniqueSigma fun _ : Unit => G).trans e) (fun _ x y n => h x y n)
    fun i j _ _ _ hij => absurd (Subsingleton.elim i j) hij

/-- **The signed counts of a pair of a frame**: near the complex structure, for generic paths,
they have modulo each prime the count of the manifold, square zero, and none without classes. -/
theorem exists_generic_signed_pair {Y : BordismB.ClosedOrientedManifold 3}
    (hY : IsRationalHomologySphere (𝓡 3) Y.carrier) (hn : ∃ n, HasPrimeCount Y.orientation n)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
    {F : WindingFrame S d} {a b : ℕ} {j : Fin 3} (hj : (0 : Fin 3) ≠ j)
    (hD : ((F.tripleW a b).pair 0 j hj).IsDiagramOf Y.orientation)
    (hsphere : ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ (F.tripleW a b).curve 0) ∩ torus (range ∘ (F.tripleW a b).curve j) →
      ∀ z, u z = u 0)
    (Δ : MultiAnalyticData (F.tripleW a b)) :
    Finite ↥(torus (range ∘ (F.tripleW a b).curve 0) ∩ torus (range ∘ (F.tripleW a b).curve j)) ∧
    ∃ U : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      U ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∃ or : CoherentOrientation {P : (F.tripleW a b).PathOn | (Δ.pairData 0 j hj).IsPath P}
          (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve j)),
        (Δ.pairData 0 j hj).HoldsForGenericPath fun J => J ∈ U →
          let G : Set (SymmetricProductSpace S d) :=
            torus (range ∘ (F.tripleW a b).curve 0) ∩ torus (range ∘ (F.tripleW a b).curve j)
          (∀ (x y : ↥G) n, IsEmpty (WhitneyClass (torus (range ∘ (F.tripleW a b).curve 0))
              (torus (range ∘ (F.tripleW a b).curve j)) x.1 y.1) →
            TriangleLevels.signedDiscs or J F.wPoint x y n = 0) ∧
          ∀ q : ℕ, q.Prime →
            (∀ v, foldedDifferential
                (fun (x y : G) n => (TriangleLevels.signedDiscs or J F.wPoint x y n : ZMod q))
              (foldedDifferential
                (fun (x y : G) n => (TriangleLevels.signedDiscs or J F.wPoint x y n : ZMod q)) v) =
                0) ∧
            (finrank (ZMod q) (LinearMap.ker (foldedDifferential
                fun (x y : G) n => (TriangleLevels.signedDiscs or J F.wPoint x y n : ZMod q))) :
                  ℤ) =
              finrank (ZMod q) (LinearMap.range (foldedDifferential
                fun (x y : G) n => (TriangleLevels.signedDiscs or J F.wPoint x y n : ZMod q))) +
              primeCount q Y := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  obtain ⟨A, B, ι, hd⟩ := id hD
  let E : AnalyticDiagram Y.orientation := KnotFloer.SurgeryFormula.analyticDiagramOfData hd
    hsphere (Δ.pairData 0 j hj).toNearlySymmetricData.exists_isNearlySymmetric
    (Δ.pairData 0 j hj).meetsEveryRegion ((Δ.pairData 0 j hj).w_mem ⟨0, one_pos⟩)
    (Δ.pairData 0 j hj).disjoint_closure
  have hg : 0 < E.genus := show 0 < d from F.μ.pos
  obtain ⟨or⟩ := E.nonempty_orientations
  obtain ⟨U, hU, G, hG, hGd, hP⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram E
    (show 0 < E.genus + 1 - 1 by omega) (AnalyticDiagram.holdsForGenericPath_and
      (holdsForGenericPath_primeCount hn E hg or)
      (holdsForGenericPath_integralCoefficients_univ hY E hg or))
  refine ⟨AnalyticBridge.finite_generator E, U, hU, or, G, hG, hGd, fun J hJ hJU => ?_⟩
  obtain ⟨hN, hc, hsq⟩ := hP J hJ hJU
  refine ⟨fun x y n h => ?_, fun q hq => ?_⟩
  · exact (congrFun (hc ⟨x, trivial⟩ ⟨y, trivial⟩) n).symm.trans
      (integralCoefficients_eq_zero_of_isEmpty or J.1 n h)
  · have : Fact q.Prime := ⟨hq⟩
    have : Finite E.Generator := AnalyticBridge.finite_generator E
    let e := (Equiv.Set.univ E.Generator).symm
    set c := fun (x y : E.Generator) n =>
      (TriangleLevels.signedDiscs (D := F.tripleW a b) (a := 0) (b := j) or J.1 F.wPoint x y n :
        ZMod q)
    have hcc : (fun (x y : (univ : Set E.Generator)) n =>
        (integralCoefficients or J.1 univ x y n : ZMod q)) = fun x y => c x.1 y.1 :=
      funext₂ fun x y => funext fun n => congrArg Int.cast (congrFun (hc x y) n)
    have hN := hN q hq
    have hsq := hsq q hq
    rw [hcc] at hN hsq
    obtain ⟨hk, hr⟩ := finrank_folded_of_equiv (k := ZMod q) e (c := c)
      (c' := fun x y => c x.1 y.1) fun _ _ _ => rfl
    refine ⟨fun v => ?_, hk ▸ hr ▸ hN⟩
    have hS : ∀ x y n, c x y n ≠ 0 → (x ∈ (univ : Set E.Generator) ↔ y ∈ univ) :=
      fun _ _ _ _ => iff_of_true trivial trivial
    obtain ⟨w, rfl⟩ := Finsupp.mapDomain_surjective (M := ZMod q)
      (f := (Subtype.val : ↥(univ : Set E.Generator) → E.Generator))
      (fun x => ⟨⟨x, trivial⟩, rfl⟩) v
    exact (congrArg (foldedDifferential c) (foldedDifferential_mapDomain hS w)).trans
      ((foldedDifferential_mapDomain hS _).trans (by rw [hsq]; exact Finsupp.mapDomain_zero))

/-- **The count from one frame**: the classes of the window each have the count of the cores. -/
theorem card_mul_primeCount_le_of_frame {Y N : BordismB.ClosedOrientedManifold 3}
    (hY : IsRationalHomologySphere (𝓡 3) Y.carrier) (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hnY : ∃ n, HasPrimeCount Y.orientation n) (hnN : ∃ n, HasPrimeCount N.orientation n)
    {q : ℕ} (hq : q.Prime) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ}
    {M : Fin d → ℝ × ℝ → ℝ} {a b : ℕ}
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hfd : ∃ (Q K' : Set S) (circ : S → Fin d) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
      HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
      F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
      ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K')
    (hcore : ((F.tripleW a b).pair 0 2 (by decide)).IsDiagramOf Y.orientation)
    (hDW : ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf N.orientation)
    (hDZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf N.orientation)
    (hsphere : ∀ c : Fin d → Circle → S, c = F.core ∨ c = F.winding a b →
      ∀ u v : ℂ → SymmetricProductSpace S d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ c) → ∀ z, u z = u 0)
    {Hw : Fin d → ℝ → ℝ} (hHw : F.IsWindingLifts a b M Hw)
    (W : Finset (ZMod (a + b + 1)))
    (hclass : ∀ l ∈ W, ∃ (t : ℤ) (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
        {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) //
          surgeryLabel (a + b + 1) (F.winding a b) Hw x.1 ∈ ({l} : Set (ZMod (a + b + 1)))}),
      ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
        v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
        t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
        (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) :
    (W.card : ℤ) * primeCount q Y ≤ primeCount q N ∧ 0 ≤ primeCount q Y := by
  have : Fact q.Prime := ⟨hq⟩
  have : LocallyPathConnectedSpace N.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y.carrier
  obtain ⟨Δ, hz⟩ := F.exists_data_mem_marked a b
  obtain ⟨hG₁, U₁, hU₁, or₁, hP₁⟩ := exists_generic_signed_pair hN hnN (j := 1) (by decide) hDW
    (hsphere _ (Or.inr rfl)) Δ
  obtain ⟨hG₂, U₂, hU₂, or₂, hP₂⟩ := exists_generic_signed_pair hY hnY (j := 2) (by decide) hcore
    (hsphere _ (Or.inl rfl)) Δ
  obtain ⟨J₁, J₂, hJ₁, hJ₂, h₁, h₂, hmid⟩ := exists_middle_signed hfd hW
    (fun f hf => hDZ.eq_zero_of_forall_isNull rfl (Diag.isNull_of_isRationalHomologySphere hN) hf)
    (fun f hf => hcore.eq_zero_of_forall_isNull rfl
      (Diag.isNull_of_isRationalHomologySphere hY) hf)
    hHw Δ hz hP₁ hP₂ (inter_mem hU₁ hU₂)
  obtain ⟨hzero, hq₁⟩ := h₁ hJ₁.1
  obtain ⟨-, hq₂⟩ := h₂ hJ₂.2
  obtain ⟨hsq, hcount⟩ := hq₁ q hq
  obtain ⟨hsqY, hcountY⟩ := hq₂ q hq
  let lab : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) → ZMod (a + b + 1) :=
    fun x => surgeryLabel (a + b + 1) (F.winding a b) Hw x.1
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) := hG₁
  have key := card_mul_excess_le lab _ (fun x y n hne => by
    rw [hzero x y n ⟨fun φ => hne
      (surgeryLabel_eq_of_whitneyClass F.isCurveFamily_lower (F.isCurveFamily_winding a b)
        hW.apply_one hHw.isLift hHw.add_two_pi (fun j => by
          simp only [windingDegree]
          split_ifs
          · rw [Int.cast_neg, neg_eq_zero]
            exact_mod_cast ZMod.natCast_self (a + b + 1)
          · exact Int.cast_zero) φ).symm⟩, Int.cast_zero])
    hsq W (e := primeCount q Y) fun l hl => by
    obtain ⟨t, E, hE⟩ := hclass l hl
    obtain ⟨hr, hk⟩ := hmid or₁ or₂ t _ E hE (ZMod q)
    rw [hk, hr]
    exact hcountY
  have := hG₂
  set c := fun (x y : ↥(torus (range ∘ (F.tripleW a b).curve 0) ∩
      torus (range ∘ (F.tripleW a b).curve 2))) n =>
    (TriangleLevels.signedDiscs (D := F.tripleW a b) (a := 0) (b := 2) or₂ J₂ F.wPoint x y n :
      ZMod q)
  have hle := Submodule.finrank_mono ((LinearMap.range_le_ker_iff (f := foldedDifferential c)
    (g := foldedDifferential c)).2 (LinearMap.ext hsqY))
  exact ⟨key.trans (sub_le_iff_le_add'.2 hcount.le), (le_add_iff_nonneg_right _).1
    ((Nat.cast_le.2 hle).trans hcountY.le)⟩

variable (Y : BordismB.ClosedOrientedManifold 3) {K : Knot.Link (𝓡 3) Y.carrier 1}
  {T : Knot.Tube K}

/-- **Large surgeries have modulo every prime nearly as many times the towers as turns.** -/
theorem exists_sub_mul_primeCount_le (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (ho : T.PreservesOrientation Y.orientation) {u : C(↥K.complement, Circle)}
    (hu : IsSeifertMap T u) (hnY : ∃ n, HasPrimeCount Y.orientation n)
    (hnN : ∀ N : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) N.carrier →
      ∃ n, HasPrimeCount N.orientation n) {q : ℕ} (hq : q.Prime) :
    ∃ C : ℕ, ∀ a : ℕ, C ≤ a → ∀ N : BordismB.ClosedOrientedManifold 3,
      IsOrientedDehnSurgery Y.orientation T (fun _ => (a : ℤ)) (fun _ => 1) N.orientation →
      IsRationalHomologySphere (𝓡 3) N.carrier →
      ((a : ℤ) - C) * primeCount q Y ≤ primeCount q N := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  obtain ⟨B, hB⟩ := exists_generic_frames ho hu
  refine ⟨2 * B + 2, fun a ha N hN hNq => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = B + 1 + b + 1 := ⟨a - (B + 2), by omega⟩
  obtain ⟨S, _, _, _, _, d, F, Hb, H, hW, hcore, hwind, hsphere, hfd, hmiddle⟩ :=
    hB (B + 1) b (by omega) (by omega)
  obtain ⟨hDW, hDZ⟩ := hwind N.carrier N.orientation hN
  obtain ⟨M, hM⟩ := exists_bandLifts hW
  obtain ⟨Hw, hHw⟩ := exists_windingLifts hW hM (B + 1) b
  obtain ⟨l₀, hl₀⟩ := hmiddle Hw hHw.isLift
  -- the labels of the window are distinct
  set s := Finset.Ioc ((B : ℤ) - (B + 1 : ℕ)) ((b : ℤ) - B) with hs
  let g : ℤ → ZMod (B + 1 + b + 1) := fun t => l₀ - t
  have hg : InjOn g s := fun t ht t' ht' he => by
    simp only [s, Finset.coe_Ioc, mem_Ioc] at ht ht'
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub t t' _).1 (sub_right_injective he)
    push_cast at hc ht ht'
    have : c = 0 := by nlinarith
    subst this
    omega
  obtain ⟨hle, hnonneg⟩ := card_mul_primeCount_le_of_frame hY hNq hnY (hnN N hNq) hq hW hfd hcore
    hDW hDZ hsphere hHw (s.image g) fun l hl => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hl
      simp only [s, Finset.mem_Ioc] at ht
      push_cast at ht
      exact ⟨t, hl₀ t (by push_cast; omega) (by omega)⟩
  rw [Finset.card_image_of_injOn hg, hs, Int.card_Ioc] at hle
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hnonneg) hle
  push_cast
  omega

/-- **Positive surgeries on Seifert framed tubes have modulo each prime at least as many times
the towers as the coefficient**, granted the matchings of the steps between stages and the
inequality of surgery triangles. -/
theorem mul_primeCount_le
    (hstep : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ [ConnectedSpace M.carrier] t (A B : AnalyticDiagram M.orientation),
        IsStageStep { carrier := M.carrier, orientation := M.orientation.toOther } .infinity t A B →
          HaveMatchedHomologies A B .infinity t)
    {q : ℕ} (hq : q.Prime)
    (htri : ∀ (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
      (T : Knot.Tube K) (a : ℤ), IsRationalHomologySphere (𝓡 3) Y.carrier →
      IsRationalHomologySphere (𝓡 3) N.carrier → IsRationalHomologySphere (𝓡 3) N'.carrier →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation →
      IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation →
      primeCount q N' ≤ primeCount q Y + primeCount q N)
    (N : BordismB.ClosedOrientedManifold 3) (u : C(↥K.complement, Circle)) {c : ℕ}
    (hY : IsRationalHomologySphere (𝓡 3) Y.carrier) (ho : T.PreservesOrientation Y.orientation)
    (hu : IsSeifertMap T u) (hc : 0 < c)
    (hN : IsOrientedDehnSurgery Y.orientation T (fun _ => (c : ℤ)) (fun _ => 1) N.orientation) :
    (c : ℤ) * primeCount q Y ≤ primeCount q N := by
  have hex : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ n, HasPrimeCount M.orientation n := fun M hM => by
    have : ConnectedSpace M.carrier := hM.2.2.2.2.1
    exact exists_hasPrimeCount hM (hstep M hM)
  refine mul_count_le (primeCount q) Y hY ho
    (exists_sub_mul_primeCount_le Y hY ho hu (hex Y hY) hex hq) (fun M hM => ?_)
    (fun a ha W hW => ?_) (fun a W W' hW hW' h h' => htri Y W W' K T a hY hW hW' h h') hc hN
  · have : ConnectedSpace M.carrier := hM.2.2.2.2.1
    exact exists_primeCount_eq_mul M hM (hstep M hM) hq
  · have h := MeridianDescent.firstHomologyOrder_of_isSeifertMap hY ho hu hW
    exact ⟨h.2 (by exact_mod_cast ha.ne'), by simpa using h.1⟩

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
