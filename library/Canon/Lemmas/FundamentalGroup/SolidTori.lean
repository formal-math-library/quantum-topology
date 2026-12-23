/-
Fundamental groups of spaces obtained by adding finitely many open solid tori.
-/
import Canon.Lemmas.FundamentalGroup.SolidTorusUnion

/-!
# Adding finitely many open solid tori

Let `X` be the union of an open path-connected subspace `U` and finitely many open solid tori
`φ i : ℂ × Circle → X` whose cores miss `U`, whose other points lie in `U`, and which meet each
other only inside `U`.  The fundamental group of `U` maps onto that of `X`, and a homomorphism
extends to `X` when it kills all meridians.

## Main results

* `FundamentalGroup.surjective_and_exists_monoidHom_of_solidTori`.
-/

open Set Topology

noncomputable section

namespace FundamentalGroup

universe v

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- The meridian of a solid torus whose points off the core lie in `U`, as a circle in `U`. -/
def meridianIn {φ : ℂ × Circle → X} (hφ : Continuous φ) (hoff : ∀ a, φ a ∈ U ↔ a.1 ≠ 0) :
    C(Circle, U) :=
  ⟨fun u => ⟨φ (u, 1), (hoff _).2 (Circle.coe_ne_zero u)⟩,
    (hφ.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _⟩

/-- The fundamental group of an open path-connected set maps onto that of the union with finitely
many solid tori, and its homomorphisms which kill the meridians extend. -/
theorem surjective_and_exists_monoidHom_of_solidTori {α : Type*} [Finite α] (hU : IsOpen U)
    [PathConnectedSpace U] {φ : α → ℂ × Circle → X} (hφ : ∀ i, IsOpenEmbedding (φ i))
    (hoff : ∀ i a, φ i a ∈ U ↔ a.1 ≠ 0)
    (hdisj : Pairwise fun i j => range (φ i) ∩ range (φ j) ⊆ U)
    (hcov : U ∪ ⋃ i, range (φ i) = univ) (x₀ : U) :
    Function.Surjective (map ⟨Subtype.val, continuous_subtype_val⟩ x₀) ∧
      ∀ {H : Type v} [Group H] (ψ : FundamentalGroup U x₀ →* H)
        (c : ∀ i, Path (meridianIn (hφ i).continuous (hoff i) 1) x₀),
        (∀ i (β : FundamentalGroup Circle 1), ψ (fundamentalGroupMulEquivOfPath (c i)
            (map (meridianIn (hφ i).continuous (hoff i)) 1 β)) = 1) →
          ∃ Ψ : FundamentalGroup X x₀.1 →* H,
            ∀ a, Ψ (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ a) = ψ a := by
  classical
  have := Fintype.ofFinite α
  let Y : Finset α → Set X := fun s => U ∪ ⋃ i ∈ s, range (φ i)
  have hUY : ∀ s, U ⊆ Y s := fun s => subset_union_left
  let e : ∀ s, C(U, Y s) := fun s => ContinuousMap.inclusion (hUY s)
  suffices h : ∀ s : Finset α, PathConnectedSpace (Y s) ∧
      Function.Surjective (map (e s) x₀) ∧
        ∀ {H : Type v} [Group H] (ψ : FundamentalGroup U x₀ →* H)
          (c : ∀ i, Path (meridianIn (hφ i).continuous (hoff i) 1) x₀),
          (∀ i (β : FundamentalGroup Circle 1), ψ (fundamentalGroupMulEquivOfPath (c i)
              (map (meridianIn (hφ i).continuous (hoff i)) 1 β)) = 1) →
            ∃ Ψ : FundamentalGroup (Y s) (e s x₀) →* H, ∀ a, Ψ (map (e s) x₀ a) = ψ a by
    obtain ⟨-, hs, hext⟩ := h Finset.univ
    have hY : Y Finset.univ = univ := by
      simp only [Y, Finset.mem_univ, iUnion_true]
      exact hcov
    let g : C(Y Finset.univ, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let g' : C(X, Y Finset.univ) := ⟨fun x => ⟨x, hY.symm.subset (mem_univ x)⟩,
      continuous_id.subtype_mk _⟩
    have h1 : ∀ a, map ⟨Subtype.val, continuous_subtype_val⟩ x₀ a =
        map g (e _ x₀) (map (e Finset.univ) x₀ a) := fun a => map_comp_apply g (e _) x₀ a
    have hgg : ∀ b, map g (e _ x₀) (map g' x₀.1 b) = b := fun b => by
      refine (map_comp_apply g g' x₀.1 b).symm.trans ?_
      show map (ContinuousMap.id X) x₀.1 b = b
      exact map_id_apply _ _
    have hgg' : ∀ b, map g' x₀.1 (map g (e Finset.univ x₀) b) = b := fun b => by
      refine (map_comp_apply g' g (e _ x₀) b).symm.trans ?_
      show map (ContinuousMap.id (Y Finset.univ)) _ b = b
      exact map_id_apply _ _
    refine ⟨fun b => ?_, fun ψ c hc => ?_⟩
    · obtain ⟨a, ha⟩ := hs (map g' x₀.1 b)
      exact ⟨a, by rw [h1, ha]; exact hgg b⟩
    · obtain ⟨Ψ, hΨ⟩ := hext ψ c hc
      exact ⟨Ψ.comp (map g' x₀.1), fun a =>
        (congrArg Ψ ((congrArg (map g' x₀.1) (h1 a)).trans (hgg' _))).trans (hΨ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : Y ∅ = U := by simp [Y]
    let g : C(Y ∅, U) := ContinuousMap.inclusion h0.subset
    have hge : ∀ a, map (e ∅) x₀ (map g (e ∅ x₀) a) = a := fun a => by
      refine (map_comp_apply (e ∅) g (e ∅ x₀) a).symm.trans ?_
      show map (ContinuousMap.id (Y ∅)) _ a = a
      exact map_id_apply _ _
    have heg : ∀ a, map g (e ∅ x₀) (map (e ∅) x₀ a) = a := fun a => by
      refine (map_comp_apply g (e ∅) x₀ a).symm.trans ?_
      show map (ContinuousMap.id U) _ a = a
      exact map_id_apply _ _
    refine ⟨?_, fun a => ⟨_, hge a⟩, fun ψ c _ => ⟨ψ.comp (map g (e ∅ x₀)), fun a => ?_⟩⟩
    · rw [h0]
      infer_instance
    · exact congrArg ψ (heg a)
  | insert l s hl ih =>
    obtain ⟨hpc, hs, hext⟩ := ih
    have hYY : Y s ⊆ Y (insert l s) := union_subset_union_right _
      (biUnion_subset_biUnion_left (by simp))
    have hopen : ∀ t, IsOpen (Y t) := fun t =>
      hU.union (isOpen_biUnion fun i _ => (hφ i).isOpen_range)
    let ι : C(Y s, Y (insert l s)) := ContinuousMap.inclusion hYY
    let φ' : ℂ × Circle → Y (insert l s) := fun a =>
      ⟨φ l a, Or.inr (mem_biUnion (Finset.mem_insert_self l s) (mem_range_self a))⟩
    let τ : C({z : ℂ // z ≠ 0} × Circle, Y s) :=
      ⟨fun q => ⟨φ l (q.1.1, q.2), Or.inl ((hoff l _).2 q.1.2)⟩,
        ((hφ l).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_snd)).subtype_mk _⟩
    have hι : IsOpenEmbedding ι := IsOpenEmbedding.inclusion hYY
      ((hopen s).preimage continuous_subtype_val)
    have hφ' : IsOpenEmbedding φ' :=
      IsOpenEmbedding.of_comp _ (hopen _).isOpenEmbedding_subtypeVal (hφ l)
    have hτ : ∀ q, ι (τ q) = φ' (q.1.1, q.2) := fun q => rfl
    have hcov' : range ι ∪ range φ' = univ := by
      refine eq_univ_of_forall fun x => ?_
      rcases x.2 with hx | hx
      · exact Or.inl ⟨⟨x.1, hUY s hx⟩, rfl⟩
      · obtain ⟨i, hi, a, ha⟩ := mem_iUnion₂.1 hx
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact Or.inr ⟨a, Subtype.ext ha⟩
        · exact Or.inl ⟨⟨x.1, Or.inr (mem_biUnion hi ⟨a, ha⟩)⟩, rfl⟩
    have hcore : ∀ a, φ' a ∈ range ι → a.1 ≠ 0 := by
      rintro a ⟨y, hy⟩
      refine (hoff l a).1 ?_
      have hy' : y.1 = φ l a := congrArg Subtype.val hy
      rcases y.2 with hyU | hyU
      · exact hy' ▸ hyU
      · obtain ⟨i, hi, hia⟩ := mem_iUnion₂.1 hyU
        exact hdisj (show i ≠ l from fun h => hl (h ▸ hi)) ⟨hy' ▸ hia, mem_range_self a⟩
    have hsurj := surjective_mapOfEq_of_solidTorus hι hφ' hτ hcov' hcore
      (y₀ := e s x₀) (x₀ := e (insert l s) x₀) rfl
    have hmap : ∀ a, mapOfEq ι (rfl : ι (e s x₀) = ι (e s x₀)) a = map ι (e s x₀) a := fun a => by
      induction a using Quotient.inductionOn with
      | _ p => exact mapOfEq_mk ι rfl p
    have hcomp : ∀ a, map (e (insert l s)) x₀ a = map ι (e s x₀) (map (e s) x₀ a) := fun a =>
      map_comp_apply ι (e s) x₀ a
    refine ⟨?_, fun b => ?_, fun ψ c hc => ?_⟩
    · have hconn : IsPathConnected (Y (insert l s)) := by
        have h := IsPathConnected.union (isPathConnected_iff_pathConnectedSpace.2 hpc)
          (isPathConnected_range (hφ l).continuous) ⟨φ l (1, 1), hUY s
            ((hoff l _).2 one_ne_zero), mem_range_self _⟩
        simp only [Y, Finset.set_biUnion_insert] at h ⊢
        rwa [union_comm (range (φ l)), ← union_assoc]
      exact isPathConnected_iff_pathConnectedSpace.1 hconn
    · obtain ⟨a', ha'⟩ := hsurj b
      obtain ⟨a, rfl⟩ := hs a'
      exact ⟨a, ((hcomp a).trans (hmap _).symm).trans ha'⟩
    · obtain ⟨ψs, hψs⟩ := hext ψ c hc
      let cl : Path (τ (circleInPunctured 1, 1)) (e s x₀) := (c l).map (e s).continuous
      obtain ⟨Ψ, hΨ⟩ := exists_monoidHom_of_solidTorus hι hφ' hτ hcov' hcore ψs cl (fun β => by
        have h : map τ _ (map (sliceLeft 1) _ (map circleInPunctured 1 β)) =
            map (e s) _ (map (meridianIn (hφ l).continuous (hoff l)) 1 β) := by
          refine ((map_comp_apply τ _ _ _).symm.trans
            (map_comp_apply _ circleInPunctured 1 β).symm).trans ?_
          exact map_comp_apply (e s) (meridianIn (hφ l).continuous (hoff l)) 1 β
        refine (congrArg (fun z => ψs (fundamentalGroupMulEquivOfPath cl z)) h).trans ?_
        exact (congrArg ψs (map_fundamentalGroupMulEquivOfPath (e s) (c l) _).symm).trans
          ((hψs _).trans (hc l β))) (x₀ := e (insert l s) x₀) rfl
      refine ⟨Ψ, fun a => ?_⟩
      rw [hcomp, ← hψs, ← hΨ]
      exact congrArg Ψ (hmap _).symm

end FundamentalGroup
