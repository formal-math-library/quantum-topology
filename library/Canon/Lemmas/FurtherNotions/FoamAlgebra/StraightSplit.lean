/-
The values of straight split diagrams in a lasagna algebra of foam homology span.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.KhovanovStudies.LasagnaKuenneth.Homology

/-!
# Straight split diagrams of foam homology

A lasagna algebra read as foam homology multiplies the classes of two drawn links side by side by
putting foams side by side.  Over a field these products make the module of the output link the
tensor product of those of the two links, by the Künneth theorem; in particular they span it.

## Main definition and results

* `FurtherNotions.FoamAlgebra.Spans A D`: the values of the diagram `D` span.
* `FurtherNotions.FoamAlgebra.exists_bijective_of_isStraightSplit`: the Künneth theorem for the values
  of straight split diagrams.
* `FurtherNotions.FoamAlgebra.spans_of_isStraightSplit`: straight split diagrams of drawn links span.
-/

open Set GlFoam FoamCat FurtherTheory.TreeChart FurtherProofs.SplitProduct
open scoped DirectSum

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- The values of the diagram `D` span the module of its output link. -/
def Spans {N : ℕ} {k : Type} [CommRing k] (A : Lasagna.Theory.{0} k N) {ι : Type} [Fintype ι]
    [LinearOrder ι] {L : ι → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (D : Lasagna.Diagram L T) : Prop :=
  Submodule.span k (range fun q : Σ d : ι → ℤ × ℤ, ∀ i, A.space (L i) (d i) =>
    DirectSum.of (fun p => A.space T p) (D.surface.degree N q.1) (A.evaluate D q.1 q.2)) = ⊤

variable {N : ℕ} {k : Type} [Field k] {A : Lasagna.Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : Lasagna.SphereLink), Lasagna.IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- The bidegree of the framed link for that of its diagram. -/
private def unframed (N : ℕ) (X : DrawnLink) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1, p.2 - ((N : ℤ) - 1) * ∑ c, X.diagram.crossingSign c)

private theorem framedDegree_unframed (X : DrawnLink) (p : ℤ × ℤ) :
    framedDegree N X (unframed N X p) = p := by
  simp [framedDegree, unframed]

private theorem unframed_framedDegree (X : DrawnLink) (p : ℤ × ℤ) :
    unframed N X (framedDegree N X p) = p := by
  simp [framedDegree, unframed]

/-- A homology class of the diagram as one of the framed link. -/
private theorem exists_gather {Z : DrawnLink} {T : Lasagna.SphereLink}
    (hZ : Lasagna.IsVerticalLink T Z.link) :
    ∃ κ : KhR N k Z.diagram →ₗ[k] ⨁ p : ℤ × ℤ, A.space T p,
      ∀ (p : ℤ × ℤ) (x : A.space T p),
        κ (e Z T hZ p x).1 = DirectSum.of (fun p => A.space T p) p x := by
  have hmem : ∀ (p : ℤ × ℤ) (y : (Z.diagram.specialHomology N ℤ k p.1 p.2 : Type)),
      KhR.of N k Z.diagram p.1 p.2 y ∈
        KhR.part N k Z.diagram (framedDegree N Z (unframed N Z p)) := fun p y => by
    rw [framedDegree_unframed]
    exact ⟨y, rfl⟩
  let κ : KhR N k Z.diagram →ₗ[k] ⨁ p : ℤ × ℤ, A.space T p :=
    KhR.lift fun i j => DirectSum.lof k (ℤ × ℤ) (fun p => A.space T p) (unframed N Z (i, j)) ∘ₗ
      (e Z T hZ (unframed N Z (i, j))).symm.toLinearMap ∘ₗ
        (KhR.of N k Z.diagram i j).codRestrict _ (hmem (i, j))
  refine ⟨κ, fun p x => ?_⟩
  obtain ⟨y, hy⟩ := (e Z T hZ p x).2
  have key : ∀ (q : ℤ × ℤ) (h : (e Z T hZ p x).1 ∈ KhR.part N k Z.diagram (framedDegree N Z q)),
      q = p → DirectSum.lof k (ℤ × ℤ) (fun p => A.space T p) q ((e Z T hZ q).symm ⟨_, h⟩) =
        DirectSum.of (fun p => A.space T p) p x := by
    rintro q h rfl
    rw [Subtype.coe_eta, LinearEquiv.symm_apply_apply]
    rfl
  have h1 := hmem _ y
  rw [hy] at h1
  refine Eq.trans ?_ (key _ h1 (unframed_framedDegree Z p))
  refine (congrArg κ hy.symm).trans ?_
  refine (KhR.lift_of _ _ _ y).trans ?_
  exact congrArg (fun y => DirectSum.lof k (ℤ × ℤ) (fun p => A.space T p) _
    ((e Z T hZ _).symm y)) (Subtype.ext hy)

/-- Homogeneous classes of the diagram are classes of the framed link. -/
private theorem exists_reading {X : DrawnLink} {K : Lasagna.SphereLink}
    (hX : Lasagna.IsVerticalLink K X.link) (p : ℤ × ℤ)
    (y : (X.diagram.specialHomology N ℤ k p.1 p.2 : Type)) :
    ∃ (q : ℤ × ℤ) (x : A.space K q), (e X K hX q x).1 = KhR.of N k X.diagram p.1 p.2 y :=
  ⟨unframed N X p, (e X K hX _).symm ⟨_, by rw [framedDegree_unframed]; exact ⟨y, rfl⟩⟩, by
    rw [LinearEquiv.apply_symm_apply]⟩

variable (e) in
/-- The classes of a framed link are those of its diagram. -/
private theorem exists_total {X : DrawnLink} {K : Lasagna.SphereLink}
    (hX : Lasagna.IsVerticalLink K X.link) :
    ∃ φ : (⨁ p : ℤ × ℤ, A.space K p) ≃ₗ[k] KhR N k X.diagram,
      ∀ (p : ℤ × ℤ) (x : A.space K p),
        φ (DirectSum.of (fun p => A.space K p) p x) = (e X K hX p x).1 := by
  obtain ⟨κ, hκ⟩ := exists_gather (e := e) hX
  let φ : (⨁ p : ℤ × ℤ, A.space K p) →ₗ[k] KhR N k X.diagram :=
    DirectSum.toModule k (ℤ × ℤ) _ fun p => (KhR.part N k X.diagram _).subtype ∘ₗ
      (e X K hX p).toLinearMap
  have hφ : ∀ (p : ℤ × ℤ) (x : A.space K p),
      φ (DirectSum.of (fun p => A.space K p) p x) = (e X K hX p x).1 := fun p x => by
    rw [← DirectSum.lof_eq_of k]
    exact DirectSum.toModule_lof (M := fun p => (A.space K p : Type)) k p x
  have hκφ : κ ∘ₗ φ = LinearMap.id := DirectSum.linearMap_ext k fun p => LinearMap.ext fun x =>
    (congrArg κ (hφ p x)).trans (hκ p x)
  refine ⟨LinearEquiv.ofBijective φ ⟨fun x y h => ?_, fun y => ?_⟩, hφ⟩
  · have h' := congrArg κ h
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hκφ] at h'
  · induction y using KhR.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add y y' hy hy' =>
      obtain ⟨⟨x, rfl⟩, x', rfl⟩ := And.intro hy hy'
      exact ⟨x + x', map_add φ x x'⟩
    | of i j y =>
      obtain ⟨q, x, hx⟩ := exists_reading (e := e) hX (i, j) y
      exact ⟨DirectSum.of (fun p => A.space K p) q x, (hφ q x).trans hx⟩

/-- **The Künneth theorem for straight split diagrams**: over a field they multiply the classes of
their two links as the tensor product does. -/
theorem exists_bijective_of_isStraightSplit (hA : IsReading A e) {X Y Z : DrawnLink}
    {L : Bool → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (hX : Lasagna.IsVerticalLink (L false) X.link) (hY : Lasagna.IsVerticalLink (L true) Y.link)
    (hZ : Lasagna.IsVerticalLink T Z.link) (hU : IsSplitUnion X Y Z) {E : Lasagna.Diagram L T}
    (hE : IsStraightSplit E) :
    ∃ M : (⨁ p : ℤ × ℤ, A.space (L false) p) →ₗ[k] (⨁ p : ℤ × ℤ, A.space (L true) p) →ₗ[k]
        ⨁ p : ℤ × ℤ, A.space T p,
      Function.Bijective (TensorProduct.lift M) ∧
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
        M (DirectSum.of (fun p => A.space (L false) p) (d false) (v false))
            (DirectSum.of (fun p => A.space (L true) p) (d true) (v true)) =
          DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) := by
  obtain ⟨φ, hφ⟩ := exists_total e hX
  obtain ⟨φ', hφ'⟩ := exists_total e hY
  obtain ⟨ψ, hψ⟩ := exists_total e hZ
  have hs := hU.2.2.2.1
  let M := ((splitMul N k hs).compl₁₂ φ.toLinearMap φ'.toLinearMap).compr₂ ψ.symm.toLinearMap
  have hM : TensorProduct.lift M = ψ.symm.toLinearMap ∘ₗ TensorProduct.lift (splitMul N k hs) ∘ₗ
      (TensorProduct.congr φ φ').toLinearMap := TensorProduct.ext' fun x y => rfl
  refine ⟨M, ?_, fun d v => ?_⟩
  · rw [hM]
    exact ψ.symm.bijective.comp ((KhovanovStudies.LasagnaKuenneth.bijective_lift_splitMul N hs
      X.uncoloured Y.uncoloured Z.uncoloured).comp (TensorProduct.congr φ φ').bijective)
  · show ψ.symm (splitMul N k hs (φ _) (φ' _)) = _
    rw [LinearEquiv.symm_apply_eq, hψ, hφ, hφ']
    exact (hA.split X Y Z L T hX hY hZ E hU hE d v _
      (isSplitProduct_splitMul N k hs X.uncoloured Y.uncoloured Z.uncoloured
        (e X _ hX _ (v false)).2 (e Y _ hY _ (v true)).2)).symm

/-- **Straight split diagrams of drawn links span** over a field. -/
theorem spans_of_isStraightSplit (hA : IsReading A e) {X Y Z : DrawnLink}
    {L : Bool → Lasagna.SphereLink} {T : Lasagna.SphereLink}
    (hX : Lasagna.IsVerticalLink (L false) X.link) (hY : Lasagna.IsVerticalLink (L true) Y.link)
    (hZ : Lasagna.IsVerticalLink T Z.link) (hU : IsSplitUnion X Y Z) {E : Lasagna.Diagram L T}
    (hE : IsStraightSplit E) : Spans A E := by
  obtain ⟨M, hM, hval⟩ := exists_bijective_of_isStraightSplit hA hX hY hZ hU hE
  refine Submodule.eq_top_iff'.2 fun w => ?_
  obtain ⟨t, rfl⟩ := hM.2 w
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => exact map_add (TensorProduct.lift M) t t' ▸ add_mem ht ht'
  | tmul x y =>
    rw [TensorProduct.lift.tmul]
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply]
      exact add_mem hx hx'
    | of p x =>
      induction y using DirectSum.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        rw [map_add]
        exact add_mem hy hy'
      | of q y =>
        let d : Bool → ℤ × ℤ := fun b => if b then q else p
        let v : ∀ b, A.space (L b) (d b) := fun b => match b with
          | false => x
          | true => y
        exact (hval d v).symm ▸ Submodule.subset_span ⟨⟨d, v⟩, rfl⟩

end FurtherNotions.FoamAlgebra

end
