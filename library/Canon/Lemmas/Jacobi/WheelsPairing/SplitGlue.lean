import Canon.Lemmas.Jacobi.CompletedDiffOp
import Canon.Lemmas.Jacobi.DiffOpLink
import Canon.Lemmas.Jacobi.FullOpenOfOpen
import Canon.Lemmas.Jacobi.Wheeling.Doubling
import Canon.Lemmas.Jacobi.Wheeling.FuseSum
import Canon.Lemmas.Jacobi.Wheeling.GlueStack
import Canon.Lemmas.LMO.GlueGraft
import Canon.Lemmas.LMO.UnionGraft

/-!
# Gluing a diagram to the legs of one of two colours

For two colours `x` and `y`, a diagram all of whose legs have the colour `x` or `y` goes to the
sum of the gluings of the legs of a fixed graph to all its legs of colour `y`, in the space of
all open diagrams, which keeps the components without legs; the legs of colour `x` stay. This
map kills the link relators at both colours, and on the doubling of a diagram it is the operator
of the fixed graph.

## Main definitions and results

* `Jacobi.FullOpenSpace.glueAlong c φ`: gluing the legs of `c` to the legs `φ l`.
* `Jacobi.TangleSpace.splitGlue`: the map.
* `Jacobi.TangleSpace.splitGlue_linkRelator`: it kills the link relators.
-/

noncomputable section

namespace Jacobi

namespace Diagram

/-- The Kirchhoff law for the edge of a leg: the graphs in which it is merged into each of the
other legs have classes with sum zero. -/
theorem sum_cls_fuseGraph {k : Type*} [CommRing k] [Invertible (2 : k)] {V L : Type*} [Fintype V]
    [DecidableEq V] [Fintype L] [DecidableEq L] (G : Diagram V L) (ℓ : L) :
    ∑ v : {v : L // v ≠ ℓ},
      (Diagram.cls k (G.fuseGraph v.1 ℓ v.2) : Space k {l : L // l ≠ ℓ}) = 0 := by
  have hgraph : ∀ v : {v : L // v ≠ ℓ}, G.fuseGraph v.1 ℓ v.2 =
      ((G.cutLeg ℓ).conj (Equiv.swap (Sum.inr v) (Sum.inl (none, 2)))).conj
        (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 1))) := by
    intro v
    rw [cutLeg, ofPerm_conj, ofPerm_conj, ← fuseEquiv_eq_cutEquiv]
    rfl
  have key := sum_cls_cutLeg_conj (R := k) G ℓ Set.univ (fun _ _ _ _ => Set.mem_univ _)
  rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) key
  rw [if_pos (Set.mem_univ _), hgraph v, cls_swap_slots (R := k) _ none (by decide), neg_neg]

/-- Equal legs give equal merged graphs. -/
theorem fuseGraph_congr_left {V L : Type*} [DecidableEq L] (G : Diagram V L) {p p' q : L}
    (h : p = p') (hp : p ≠ q) (hp' : p' ≠ q) : G.fuseGraph p q hp = G.fuseGraph p' q hp' := by
  subst h
  rfl

end Diagram

namespace FullOpenSpace

open Diagram

variable {k : Type*} [CommRing k] {L M M' : Type*} [Fintype L] [DecidableEq L] [Fintype M]
  [DecidableEq M] [Fintype M'] [DecidableEq M']

/-- Gluing the legs `l` of `c` to the legs `φ l` of a graph, in the space of all open
diagrams. -/
def glueAlong (c : Space k L) (φ : L ↪ M) : Space k M →ₗ[k] FullOpenSpace k :=
  (ofSpace k {x : L ⊕ M // matching φ x = x}).comp
    ((Space.contract k 1 (matching φ) (matching_matching φ)).comp (Space.union k c))

/-- The value on two graphs is the glued graph. -/
theorem glueAlong_cls_cls {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (C : Diagram V L) (φ : L ↪ M) (D : Diagram W M) :
    glueAlong (C.cls k) φ (D.cls k) = cls k ((C.sum D).glue (matching φ)
      ((C.sum D).glueValid_of_involutive (matching_matching φ))) := by
  rw [glueAlong, LinearMap.comp_apply, LinearMap.comp_apply, Space.union_cls_cls,
    Space.contract_cls, one_pow, one_smul, ofSpace_cls]

/-- The gluing is linear in the glued graph. -/
theorem glueAlong_add (c c' : Space k L) (φ : L ↪ M) :
    glueAlong (c + c') φ = glueAlong c φ + glueAlong c' φ :=
  LinearMap.ext fun x => by simp [glueAlong]

/-- The gluing is linear in the glued graph. -/
theorem glueAlong_smul (r : k) (c : Space k L) (φ : L ↪ M) :
    glueAlong (r • c) φ = r • glueAlong c φ :=
  LinearMap.ext fun x => by simp [glueAlong]

/-- The gluing does not depend on the names of the legs of the second graph. -/
theorem glueAlong_relabelLegs (c : Space k L) (φ : L ↪ M) (g : M ≃ M') (x : Space k M) :
    glueAlong c (φ.trans g.toEmbedding) (Space.relabelLegs k g x) = glueAlong c φ x := by
  have h : ∀ z, matching (φ.trans g.toEmbedding) (Equiv.sumCongr (Equiv.refl L) g z) =
      Equiv.sumCongr (Equiv.refl L) g (matching φ z) :=
    matching_sumCongr (Equiv.refl L) g φ _ fun _ => rfl
  rw [glueAlong, glueAlong, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, Space.union_relabelLegs_right,
    Space.contract_relabelLegs k 1 (Equiv.sumCongr (Equiv.refl L) g) (matching_matching φ)
      (matching_matching _) h, ofSpace_relabelLegs]

/-- Merging a leg into the legs that are not glued gives zero in the sum: it is the Kirchhoff
law of the glued graph. -/
theorem sum_glueAlong_fuseGraph_free [Invertible (2 : k)] {V : Type*} [Fintype V] [DecidableEq V]
    (c : Space k L) (G : Diagram V M) (ℓ : M) (φ : L ↪ {m : M // m ≠ ℓ}) :
    ∑ v : {v : M // v ≠ ℓ}, (if ∃ l, φ l = v then 0 else
      glueAlong c φ (Diagram.cls k (G.fuseGraph v.1 ℓ v.2))) = 0 := by
  induction c using Space.induction_on with
  | h0 => simp [glueAlong]
  | hadd a b ha hb =>
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) ha hb).trans (add_zero 0)))
    split_ifs <;> simp [glueAlong_add]
  | hsmul r a ha =>
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      ((Finset.smul_sum (r := r)).symm.trans ((congrArg (r • ·) ha).trans (smul_zero r)))
    split_ifs <;> simp [glueAlong_smul]
  | hof n C =>
    set φ' : L ↪ M := φ.trans (Function.Embedding.subtype _)
    set hv := (C.sum G).glueValid_of_involutive (matching_matching φ')
    set G' := (C.sum G).glue (matching φ') hv
    set Q : {x : L ⊕ M // matching φ' x = x} :=
      ⟨Sum.inr ℓ, matching_trans_subtype_inr_right ℓ φ⟩
    let f : {w : {x : L ⊕ M // matching φ' x = x} // w ≠ Q} → {v : M // v ≠ ℓ} := fun w =>
      ⟨freeLeg φ' w.1, fun e => w.2 (Subtype.ext ((inr_freeLeg φ' w.1).symm.trans
        (congrArg Sum.inr e)))⟩
    have hf : ∀ w l, φ l ≠ f w := fun w l e => by
      obtain ⟨y, hy, hy'⟩ := (matching_eq_self_iff φ' w.1.1).mp w.1.2
      exact hy' ⟨l, Sum.inr_injective ((congrArg Sum.inr (congrArg Subtype.val e)).trans
        ((inr_freeLeg φ' w.1).trans hy))⟩
    refine (Fintype.sum_of_injective f (fun a b e => Subtype.ext (freeLeg_injective φ'
      (congrArg Subtype.val e)))
      (fun w => ofSpace k _ (Diagram.cls k (G'.fuseGraph w.1 Q w.2))) _ (fun v hv' => ?_)
      fun w => ?_).symm.trans ((map_sum _ _ _).symm.trans
        ((congrArg (ofSpace k _) (sum_cls_fuseGraph G' Q)).trans (map_zero _)))
    · refine if_pos (by_contra fun hne => hv' ?_)
      have hφ : ∀ l, φ l ≠ v := fun l e => hne ⟨l, e⟩
      exact ⟨⟨⟨Sum.inr v.1, matching_trans_subtype_inr_left v.1 ℓ v.2 φ hφ⟩,
        fun e => v.2 (Sum.inr_injective (congrArg Subtype.val e))⟩, rfl⟩
    · rw [if_neg fun ⟨l, e⟩ => hf w l e]
      have hP : (⟨Sum.inr (f w).1,
          matching_trans_subtype_inr_left (f w).1 ℓ (f w).2 φ (hf w)⟩ :
            {x : L ⊕ M // matching φ' x = x}) = w.1 := Subtype.ext (inr_freeLeg φ' w.1)
      have hne : (⟨Sum.inr (f w).1,
          matching_trans_subtype_inr_left (f w).1 ℓ (f w).2 φ (hf w)⟩ :
            {x : L ⊕ M // matching φ' x = x}) ≠ Q := hP ▸ w.2
      rw [← Diagram.cls_fin, glueAlong_cls_cls, glue_sum_fuseGraph (f w).1 ℓ (f w).2 φ (hf w)
        C G hne hv, cls_map, ofSpace_cls]
      congr 1
      exact (fuseGraph_congr_left G' hP hne w.2).symm

end FullOpenSpace

namespace TangleSpace

open TangleDiagram FullOpenSpace

variable {k : Type*} [CommRing k] {S : Type} {L : Type} [Fintype L] [DecidableEq L]

/-- The legs in the image of `φ` have the colour `y` and all others the colour `x`. -/
def IsSplit (x y : S) (D : TangleDiagram S) (φ : L ↪ D.L) : Prop :=
  ∀ l, (l ∈ Set.range φ → l ∈ D.legs y) ∧ (l ∉ Set.range φ → l ∈ D.legs x)

open Classical in
/-- The sum of the gluings of `c` to all legs of the colour `y` of a diagram whose legs have the
colours `x` and `y`. -/
def splitValue (c : Space k L) (x y : S) (D : TangleDiagram S) : FullOpenSpace k :=
  ∑ φ : L ↪ D.L, if IsSplit x y D φ then glueAlong c φ (D.graph.cls k) else 0

variable {κ : S → SiteKind} (c : Space k L) (x y : S)

/-- The value does not change under an identification of diagrams. -/
theorem splitValue_iso {D E : TangleDiagram S} (h : Iso κ D E) :
    splitValue c x y E = splitValue c x y D := by
  classical
  obtain ⟨f, g, hg, hl⟩ := h
  have hmem : ∀ s l, g l ∈ E.legs s ↔ l ∈ D.legs s := fun s l => by
    rw [(SiteKind.SameLegs.perm (hl s)).mem_iff, List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => g.injective e ▸ ha, fun ha => ⟨l, ha, rfl⟩⟩
  refine (Fintype.sum_equiv (Equiv.embeddingCongr (Equiv.refl L) g) _ _ fun φ => ?_).symm
  have hrange : ∀ l, g l ∈ Set.range (Equiv.embeddingCongr (Equiv.refl L) g φ) ↔
      l ∈ Set.range φ := fun l =>
    ⟨fun ⟨a, ha⟩ => ⟨a, g.injective ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg g ha⟩⟩
  have hiff : IsSplit x y E (Equiv.embeddingCongr (Equiv.refl L) g φ) ↔ IsSplit x y D φ := by
    constructor
    · intro hs l
      have := hs (g l)
      rwa [hrange, hmem, hmem] at this
    · intro hs l
      obtain ⟨l, rfl⟩ := g.surjective l
      rw [hrange, hmem, hmem]
      exact hs l
  have hgraph : E.graph.cls k = Space.relabelLegs k g (D.graph.cls k) := by
    rw [Space.relabelLegs_cls, hg, ← Diagram.cls_relabel (D.graph.relabelLegs g) f]
    congr 1
    unfold Diagram.relabel Diagram.relabelLegs
    rw [Diagram.map_map]
    congr 1
    ext (⟨v, i⟩ | l) <;> rfl
  have he : Equiv.embeddingCongr (Equiv.refl L) g φ = φ.trans g.toEmbedding := by
    ext l
    rfl
  rw [if_congr hiff rfl rfl, hgraph, he, glueAlong_relabelLegs]

/-- The value vanishes on a diagram with a leg of a third colour. -/
theorem splitValue_eq_zero {D : TangleDiagram S} {s : S} {l : D.L} (hl : l ∈ D.legs s)
    (hx : s ≠ x) (hy : s ≠ y) : splitValue c x y D = 0 := by
  classical
  refine Finset.sum_eq_zero fun φ _ => if_neg fun h => ?_
  by_cases hr : l ∈ Set.range φ
  · exact D.legs_disjoint s y hy hl ((h l).1 hr)
  · exact D.legs_disjoint s x hx hl ((h l).2 hr)

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
  (hx : κ x = SiteKind.asterisk) (hy : κ y = SiteKind.asterisk)

/-- The map that glues `c` to all legs of the colour `y` of the diagrams whose legs have the
colours `x` and `y`, and kills the other diagrams. -/
def splitGlue : TangleSpace k κ →ₗ[k] FullOpenSpace k :=
  lift (splitValue c x y) (fun _ _ h => splitValue_iso c x y h)
    (fun D v i j hij => by
      classical
      unfold splitValue
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun (φ : L ↪ D.L) _ => ?_
      by_cases h : IsSplit x y D φ
      · rw [if_pos h, if_pos (by exact h), ← map_neg, ← Diagram.cls_swap_slots D.graph v hij]
        rfl
      · rw [if_neg h, if_neg (by exact h), neg_zero])
    (fun D v w hD hvw => by
      classical
      unfold splitValue
      refine Eq.trans (Finset.sum_congr rfl fun (φ : L ↪ D.L) _ => ?_) Finset.sum_add_distrib
      by_cases h : IsSplit x y D φ
      · rw [if_pos h, if_pos (by exact h), if_pos (by exact h)]
        exact (congrArg (glueAlong c φ) (Diagram.cls_ihx D.graph hvw hD)).trans (map_add _ _ _)
      · rw [if_neg h, if_neg (by exact h), if_neg (by exact h), add_zero])
    (fun D s l₁ l₂ p q hpq hs hl => by
      have hsx : s ≠ x := fun e => by rw [e, hx] at hs; rcases hs with h | h <;> cases h
      have hsy : s ≠ y := fun e => by rw [e, hy] at hs; rcases hs with h | h <;> cases h
      have hp : p ∈ D.legs s := by rw [hl]; simp
      rw [splitValue_eq_zero c x y hp hsx hsy,
        splitValue_eq_zero c x y (D := D.permLegs (Equiv.swap p q))
          (List.mem_map_of_mem hp) hsx hsy,
        splitValue_eq_zero c x y (D := D.fuse p q hpq) (l := ⟨p, hpq⟩)
          ((mem_fuse_legs D hpq s _).mpr hp) hsx hsy, sub_zero])
    (fun D s _ hs _ => by
      rcases hκ.out s with h | h <;> rw [h] at hs <;> cases hs)

/-- The value on the class of a diagram. -/
theorem splitGlue_of (D : TangleDiagram S) :
    splitGlue c x y hx hy (of k κ D) = splitValue c x y D :=
  lift_of _ _ _ _ _ _ D

variable {x y}

/-- The map kills the link relators at `x` and at `y`. -/
theorem splitGlue_linkRelator [Invertible (2 : k)] (hxy : x ≠ y) (D : TangleDiagram S) (ℓ : D.L)
    {s : S} (hs : s = x ∨ s = y) : splitGlue c x y hx hy (linkRelator κ s D ℓ) = 0 := by
  classical
  unfold linkRelator
  rw [map_sum]
  let P : (L ↪ {l : D.L // l ≠ ℓ}) → Prop := fun φ => ∀ l : {l : D.L // l ≠ ℓ},
    (l ∈ Set.range φ → l.1 ∈ D.legs y) ∧ (l ∉ Set.range φ → l.1 ∈ D.legs x)
  have hP : ∀ (v : {v : D.L // v ≠ ℓ}) φ, IsSplit x y (D.fuse v.1 ℓ v.2) φ ↔ P φ := fun v φ =>
    forall_congr' fun l => and_congr (imp_congr_right fun _ => mem_fuse_legs D v.2 y l)
      (imp_congr_right fun _ => mem_fuse_legs D v.2 x l)
  let T : (L ↪ {l : D.L // l ≠ ℓ}) → {v : D.L // v ≠ ℓ} → FullOpenSpace k := fun φ v =>
    glueAlong c φ (Diagram.cls k (D.graph.fuseGraph v.1 ℓ v.2))
  have hterm : ∀ v : {v : D.L // v ≠ ℓ},
      splitGlue c x y hx hy (if v.1 ∈ D.legs s then of k κ (D.fuse v.1 ℓ v.2) else 0) =
        ∑ φ, if P φ then (if v.1 ∈ D.legs s then T φ v else 0) else 0 := fun v => by
    by_cases hv : v.1 ∈ D.legs s
    · rw [if_pos hv, splitGlue_of]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [if_congr (hP v φ) rfl rfl, if_pos hv]
      rfl
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hφ : P φ
  swap
  · simp [hφ]
  simp only [if_pos hφ]
  have hfree : ∑ v, (if v.1 ∈ D.legs x then T φ v else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
      (sum_glueAlong_fuseGraph_free c D.graph ℓ φ)
    by_cases hr : ∃ l, φ l = v
    · rw [if_pos hr, if_neg fun h => D.legs_disjoint x y hxy h ((hφ v).1 hr)]
    · rw [if_neg hr, if_pos ((hφ v).2 hr)]
  rcases hs with rfl | rfl
  · exact hfree
  have hsplit : ∑ v, (if v.1 ∈ D.legs s then T φ v else 0) = ∑ v, T φ v := by
    rw [← add_zero (∑ v, if v.1 ∈ D.legs s then T φ v else 0)]
    conv_lhs => arg 2; rw [← hfree]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hr : v ∈ Set.range φ
    · have h := (hφ v).1 hr
      rw [if_pos h, if_neg fun h' => D.legs_disjoint x s hxy h' h, add_zero]
    · have h := (hφ v).2 hr
      rw [if_pos h, if_neg fun h' => D.legs_disjoint x s hxy h h', zero_add]
  rw [hsplit, ← map_sum, Diagram.sum_cls_fuseGraph, map_zero]

/-- The map kills the combinations of link relators at `x` and at `y`. -/
theorem splitGlue_eq_zero_of_mem [Invertible (2 : k)] (hxy : x ≠ y) {z : TangleSpace k κ}
    (hz : z ∈ linkRelators κ x ⊔ linkRelators κ y) : splitGlue c x y hx hy z = 0 := by
  refine (show linkRelators κ x ⊔ linkRelators κ y ≤
    LinearMap.ker (splitGlue c x y hx hy) from sup_le ?_ ?_) hz <;>
  refine Submodule.span_le.mpr ?_ <;> rintro _ ⟨D, t, ℓ, -, -, rfl⟩
  · exact splitGlue_linkRelator c hx hy hxy D ℓ (Or.inl rfl)
  · exact splitGlue_linkRelator c hx hy hxy D ℓ (Or.inr rfl)

end TangleSpace

end Jacobi

end
