/-
Good data on a cobordism of foams as regular data over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularDatum
import Canon.Lemmas.FurtherProofs.Webs.EndSymmetries
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion
import Canon.Lemmas.FurtherProofs.Webs.OfficialFamily
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow

/-!
# Regular data of a cobordism of foams

The instantons on a cobordism of foams with good data solve equations over the orbifold, one for
each marked bundle.  These equations are regular data over the orbifold.

## Main results

* `InstantonWeb.CylinderCobordism.exists_isRegularDatum`: **good data** are regular.
* `InstantonWeb.CylinderCobordism.exists_isRegularDatumOver`: they are perturbed over the solid tori
  of the perturbations only.
-/

open scoped Manifold ContDiff Quaternion
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.InstantonKnot (AllAvoid)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Terms on the ends which only depend on the slices. -/
private theorem IsProductSystem.isLate {G : T.Stretch} {R : ℝ} {η : Type*} {Ω : Set M}
    {t : η → M → ℝ} {N' : η → Set M} {J' : η → Set ℝ} (h : W.IsProductSystem G 0 R Ω t N' J')
    {q : (M → FormSpace) → M → FormSpace} (hq : F.IsSliced Ω t N' q) (hR : 0 < R)
    (h0 : ∀ A x, W.time x < R → q A x = 0) : W.IsLate q R := by
  refine ⟨fun _ hx => h0 _ _ hx, fun k A B x hA hB hx hAB => ?_⟩
  obtain hx₀ | hx₀ := lt_or_ge (W.time x) R
  · rw [h0 _ _ hx₀, h0 _ _ hx₀]
  obtain ⟨j, c, h1, h2⟩ := h.exists_eq k
  have hxj : x ∈ N' j := h1 ▸ ⟨hx, hR.trans_le hx₀⟩
  exact hq.eq_of_slice j hA hB hxj fun y hy hyx => hAB y (h1.subset hy).1 (by
    linarith [h2 y hy, h2 x hxj])

end FurtherProofs.Orbifold.QuaternionBundle.Ends

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w}
  {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c : MarkedConnection X.atlas U₄ w₄}

local instance : BorelSpace M := ⟨rfl⟩

variable (haf : Official.IsFree a) (hbf : Official.IsFree b)
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} (hg : X.IsGoodUpTo 0)
  (hα : X.left.IsAsymptotic c α (Iic (-1))) (hβ : X.right.IsAsymptotic c β (Ici 2))
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}
  (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
  (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
  (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
  {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
  (h0 : ∀ s ≤ δ + r, X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
    X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0)
  (m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
  {C : Set (Bifold X.atlas)} (hC : X.IsMarkedRegion C)
include haf hbf hg hT hT' hδ hr h0 hC

/-- **Good data** are regular data over the orbifold, for each marked bundle.  They are perturbed on
the ends only, over sets which contain the solid tori of the perturbations. -/
theorem exists_isRegularDatumOver {Z : ∀ e, Set (X.slices ha hb α β e).Slice}
    (hZ : ∀ e, IsClosed (Z e))
    (hTZ : ∀ e, DependsOn (X.sliceTerm ha hb T T' e).majorant.toFun (Z e))
    (hlZ : AllAvoid X.leftEnd.auxiliary (Z (.inl 0))ᶜ)
    (hrZ : AllAvoid X.rightEnd.auxiliary (Z (.inr 0))ᶜ) :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ m.IsTermOf (Q.term ()) (X.endTerm ha hb α β) ∧
      m.ends.IsLate (Q.term ()) r ∧ ModTwoSlice.IsRegularDatum (N := fun e => (hN e).slice) Q m.ends
        (X.endGroup ha hb α β) C ∧ ∀ D, m.ends.region r Z ⊆ D → Q.IsWithin D := by
  obtain ⟨Q, hQ1, hQ, hQs, hQt, hQC⟩ :=
    X.exists_familyOver hα hβ hT hT' hδ.le hr h0 m hZ hTZ hlZ hrZ
  obtain ⟨η, Ω, t, N', J', h1, -, h2⟩ := hQs ()
  have hW := hQC {x | r ≤ m.ends.time x} (m.ends.region_subset hr)
  have hC' := hQC C fun x hx =>
    hC.mem_of_time_pos hδ.le m (hr.trans_le (m.ends.region_subset hr hx))
  exact ⟨Q, hQ1, hQt, h1.isLate h2 hr fun A x hx => hW.term_eq_zero (not_le.2 hx) () A, ⟨hQ,
    ⟨r, 0, r, le_rfl, hr, le_rfl, η, Ω, t, N', J', h1, h2⟩,
    X.mem_commutingData haf hbf hT hT' hδ.le hQt _, X.isRegularBelow ha hb hX hg hα hβ hT hT'
      (hN (.inl 0)).slice.isRegular (hN (.inr 0)).slice.isRegular hδ
      (fun s hs => h0 s (by linarith)) m hQ1 hQt hC.isClosed (fun p => hC.mem_of_lt) hC.subset
      hC'⟩, hQC⟩

/-- **Good data** are regular data over the orbifold, for each marked bundle. -/
theorem exists_isRegularDatum :
    ∃ Q : Family m.bundle Unit, Q.metric () = 1 ∧ m.IsTermOf (Q.term ()) (X.endTerm ha hb α β) ∧
      Q.IsWithin {x | r ≤ m.ends.time x} ∧ m.ends.IsLate (Q.term ()) r ∧
        ModTwoSlice.IsRegularDatum (N := fun e => (hN e).slice) Q m.ends
          (X.endGroup ha hb α β) C := by
  have h {A : BifoldAtlas 3 (𝓡 3) M S} (π : Perturbation A U w) : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  have h' {A : BifoldAtlas 3 (𝓡 3) M S'} (π : Perturbation A U' w') : AllAvoid π univᶜ :=
    List.forall_iff_forall_mem.2 fun _ _ _ _ _ _ h => h trivial
  obtain ⟨Q, h1, h2, h3, h4, h5⟩ := X.exists_isRegularDatumOver haf hbf hg hα hβ hT hT' hN hδ hr h0
    m hC (Z := fun _ => univ) (fun _ => isClosed_univ) (fun _ => dependsOn_univ _) (h _) (h' _)
  exact ⟨Q, h1, h2, h5 _ (m.ends.region_subset hr), h3, h4⟩

end InstantonWeb.CylinderCobordism
