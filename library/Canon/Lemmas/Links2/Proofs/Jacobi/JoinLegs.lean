/-
Joining legs of a uni-trivalent graph in pairs: the operation of the proofs and the official one.
-/
import Canon.Bridge.Proofs.LMO.Contract

/-!
# Joining legs in pairs

The proofs join the legs `J` of a graph with the legs `J ⊕ L` in pairs, along a pairing `σ` of `J`,
a permutation of order two without fixed points; the legs `L` remain, and every circle without
vertices counts as a scalar `c`.  The official contraction glues the legs along any involution; the
legs that it fixes remain.  The two operations agree for all inputs.

## Main statements

* `Published2.Links.JoinLegs.legged_contract`: joining along `σ` is the official contraction along
  the involution that is `σ` on `J` and fixes `L`.
* `Published2.Links.JoinLegs.contract_eq_joinLegsCls`: every official contraction arises in this
  way.
-/

noncomputable section

open Jacobi Jacobi.Diagram Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Published2.Links.JoinLegs

section Circles

variable {V L : Type} {σ : Equiv.Perm L} {γ : Equiv.Perm (HalfEdge V L)}

/-- Two half-edges are joined in the official sense exactly when they lie on one path or circle in
the sense of the proofs. -/
theorem joined_iff (hγ : ∀ z, γ z = legMap σ z) (D : Diagram V L) (x y : HalfEdge V L) :
    D.Joined σ x y ↔ Quot.mk (ArcStep D.toLegged.mate γ) x = Quot.mk _ y := by
  have h : (fun z z' => z' = D.pair z ∨ z' = legMap σ z) = ArcStep D.toLegged.mate γ := by
    funext z z'
    rw [ArcStep, hγ]
    rfl
  show Relation.EqvGen (fun z z' => z' = D.pair z ∨ z' = legMap σ z) x y ↔ _
  rw [h]
  exact ⟨Quot.eqvGen_sound, Quot.eqvGen_exact⟩

variable [DecidableEq V] [DecidableEq L] [Fintype L]

/-- A chain of glued edges never ends exactly when it is on a circle. -/
theorem noEnd_iff_forall_joined (hσ : ∀ l, σ (σ l) = l) (D : Diagram V L) (z : HalfEdge V L) :
    D.NoEnd σ z ↔ ∀ y, D.Joined σ z y → legMap σ y ≠ y := by
  refine ⟨fun h y hy hfix => ?_, fun h n => h _ (joined_chase D σ n _)⟩
  obtain ⟨l, rfl⟩ := h.exists_leg
  obtain ⟨i, -, hi | hi⟩ := eq_iterate_of_joined hσ h hy
  · exact (noEnd_iterate h i).ne (hi ▸ hfix)
  · refine (noEnd_iterate h i).ne ?_
    rw [← hi, ← hfix, hi, legMap_legMap hσ]

/-- **The circles that arise from joining legs** are counted in the same way. -/
theorem glueLoops_eq_numCircles (hσ : ∀ l, σ (σ l) = l) (hγ : ∀ z, γ z = legMap σ z)
    (D : Diagram V L) : D.glueLoops σ = numCircles D.toLegged.mate γ := by
  classical
  set S := Finset.univ.filter fun l : L =>
    legMap σ (D.chase σ (Fintype.card L) (Sum.inr l)) ≠ D.chase σ (Fintype.card L) (Sum.inr l)
  have hS : ∀ l, l ∈ S ↔ D.NoEnd σ (Sum.inr l) := fun l => by
    simp [S, noEnd_iff D σ.injective]
  let C : L → ArcComponent D.toLegged.mate γ := fun l => Quot.mk _ (Sum.inr l)
  have hclosed : ∀ l ∈ S, ∀ p, Quot.mk (ArcStep D.toLegged.mate γ) p = C l → γ p ≠ p := by
    intro l hl p hp
    rw [hγ]
    exact (noEnd_iff_forall_joined hσ D _).1 ((hS l).1 hl) p ((joined_iff hγ D _ _).2 hp.symm)
  have e₂ : ∀ a ∈ S, ∀ b ∈ S, (D.chainLegs σ a = D.chainLegs σ b ↔ C a = C b) := by
    intro a ha b hb
    rw [← joined_iff hγ]
    constructor
    · intro h
      have hb' : b ∈ D.chainLegs σ a := by
        rw [h, mem_chainLegs_iff hσ ((hS b).1 hb)]
        exact Diagram.Joined.refl D σ _
      exact (mem_chainLegs_iff hσ ((hS a).1 ha) b).1 hb'
    · intro h
      ext l
      rw [mem_chainLegs_iff hσ ((hS a).1 ha), mem_chainLegs_iff hσ ((hS b).1 hb)]
      exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  rw [glueLoops, numCircles]
  change (S.image (D.chainLegs σ)).card = _
  have hex : ∀ c : ClosedComponent D.toLegged.mate γ, ∃ l ∈ S, C l = c.1 := fun c => by
    obtain ⟨z, hz⟩ := Quot.exists_rep c.1
    have hne := c.2 _ hz
    rw [hγ] at hne
    rcases z with a | l
    · exact absurd rfl hne
    · refine ⟨l, (hS l).2 ((noEnd_iff_forall_joined hσ D _).2 fun y hy hfix => ?_), hz⟩
      exact c.2 y (((joined_iff hγ D _ _).1 hy).symm.trans hz) (by rw [hγ, hfix])
  choose l hl hlc using hex
  let φ : ClosedComponent D.toLegged.mate γ → S.image (D.chainLegs σ) := fun c =>
    ⟨D.chainLegs σ (l c), Finset.mem_image_of_mem _ (hl c)⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro c c' h
      refine Subtype.ext ?_
      rw [← hlc, ← hlc, ← e₂ _ (hl c) _ (hl c')]
      exact congrArg Subtype.val h
    · rintro ⟨s, hs⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs
      exact ⟨⟨C a, hclosed a ha⟩, Subtype.ext ((e₂ _ (hl _) a ha).2 (hlc _))⟩
  rw [Nat.card_eq_of_bijective φ hφ, Nat.card_eq_fintype_card, Fintype.card_coe]

end Circles

section Join

variable {V J L : Type} {σ : Equiv.Perm J} (hσ : Function.Involutive σ) (hne : ∀ j, σ j ≠ j)

variable (L) in
/-- The pairing of some legs, as a permutation of all legs: it fixes the others. -/
def extend (σ : Equiv.Perm J) : Equiv.Perm (J ⊕ L) := σ.sumCongr (Equiv.refl L)

include hσ in
theorem extend_extend (l : J ⊕ L) : extend L σ (extend L σ l) = l := by
  rcases l with j | l
  · exact congrArg Sum.inl (hσ j)
  · rfl

/-- The remaining legs are those that the pairing fixes. -/
def remaining (L : Type) : L ≃ {l : J ⊕ L // extend L σ l = l} :=
  .ofBijective (fun l => ⟨.inr l, rfl⟩)
    ⟨fun _ _ h => Sum.inr_injective (congrArg Subtype.val h), by
      rintro ⟨j | l, h⟩
      exacts [absurd (Sum.inl_injective h) (hne j), ⟨l, rfl⟩]⟩

theorem legGluing_eq (z : HalfEdge V (J ⊕ L)) : legGluing σ z = legMap (extend L σ) z := by
  rcases z with a | j | l <;> rfl

variable [DecidableEq V] [Fintype V] [DecidableEq J] [Fintype J] [DecidableEq L] [Fintype L]

/-- **Joining legs in pairs, on graphs**: the graph of the proofs is the official glued graph. -/
theorem toLegged_glue (D : Diagram V (J ⊕ L)) :
    (D.glue (extend L σ) (D.glueValid_of_involutive (extend_extend hσ))).toLegged =
      (joinLegs D.toLegged σ hσ hne).mapLegs (remaining hne L) := by
  refine eq_of_mate fun p => ?_
  obtain ⟨q, rfl⟩ := ((Equiv.refl (V × Fin 3)).sumCongr (remaining hne L)).surjective p
  have hincl : ∀ q : LeggedPort V L,
      glueIncl (extend L σ) ((Equiv.refl _).sumCongr (remaining hne L) q) = freePort q := by
    rintro (a | l) <;> rfl
  rw [mapLegs, map_mate]
  refine glueIncl_injective (extend L σ) ?_
  change glueIncl _ ((D.glue (extend L σ) _).pair _) = _
  rw [glueIncl_glue_pair, hincl, hincl]
  refine D.glueEnd_eq_of_joined (extend_extend hσ) ?_ ?_ ?_ ?_
  · rw [← legGluing_eq, legGluing_freePort]
  · rw [← legGluing_eq, legGluing_freePort]
  · have hinj : Function.Injective (freePort : LeggedPort V L → LeggedPort V (J ⊕ L)) :=
      Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
    exact hinj.ne ((joinLegs D.toLegged σ hσ hne).mate_ne q)
  · exact (joined_iff legGluing_eq D _ _).2 (mk_joinLegs_mate D.toLegged σ hσ hne q).symm

variable {R : Type*} [CommRing R]

/-- **Joining legs in pairs, on classes.**  For a pairing `σ` of the legs in `J` the operation of
the proofs is the official contraction along the involution that is `σ` on `J` and fixes the legs in
`L`; circles count the same scalar `c`. -/
theorem legged_contract (c : R) (x : Space R (J ⊕ L)) :
    Space.legged R _ (Space.contract R c (extend L σ) (extend_extend hσ) x) =
      mapLegsCls R (remaining hne L) (joinLegsCls R c hσ hne (Space.legged R _ x)) := by
  refine LinearMap.congr_fun
    (f := (Space.legged R _).toLinearMap ∘ₗ Space.contract R c (extend L σ) (extend_extend hσ))
    (g := mapLegsCls R (remaining hne L) ∘ₗ joinLegsCls R c hσ hne ∘ₗ
      (Space.legged R _).toLinearMap) (Space.hom_ext fun n D => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin]
  rw [Space.contract_cls, map_smul, Space.legged_cls, Space.legged_cls, joinLegsCls_cls, joinValue,
    map_smul, mapLegsCls_cls, toLegged_glue hσ hne,
    glueLoops_eq_numCircles (extend_extend hσ) legGluing_eq]
  rfl

end Join

section Split

variable {L : Type} {m : L → L} (hm : ∀ l, m (m l) = l)

/-- An involution, on the legs that it moves. -/
def moved : Equiv.Perm {l // m l ≠ l} :=
  Function.Involutive.toPerm (fun l => ⟨m l, fun h => l.2 (by rw [hm] at h; exact h.symm)⟩)
    fun l => Subtype.ext (hm l)

theorem moved_involutive : Function.Involutive (moved hm) := fun l => Subtype.ext (hm l)

theorem moved_ne (l : {l // m l ≠ l}) : moved hm l ≠ l := fun h => l.2 (congrArg Subtype.val h)

variable [DecidableEq L]

/-- The legs that an involution moves, and those that it fixes. -/
def split (m : L → L) : L ≃ {l // m l ≠ l} ⊕ {l // m l = l} :=
  (Equiv.sumCompl fun l => m l ≠ l).symm.trans
    ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight fun _ => not_not))

theorem split_of_ne {l : L} (h : m l ≠ l) : split m l = .inl ⟨l, h⟩ := by
  rw [split, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos (p := fun l => m l ≠ l) h]
  rfl

theorem split_of_eq {l : L} (h : m l = l) : split m l = .inr ⟨l, h⟩ := by
  rw [split, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg (p := fun l => m l ≠ l)
    (not_not.2 h)]
  rfl

/-- The splitting of the legs respects the involution. -/
theorem extend_split (l : L) : extend _ (moved hm) (split m l) = split m (m l) := by
  by_cases h : m l = l
  · rw [h, split_of_eq h]
    rfl
  · have h' : m (m l) ≠ m l := (moved hm ⟨l, h⟩).2
    rw [split_of_ne h, split_of_ne h']
    rfl

variable [Fintype L]

/-- **Every official contraction is a joining of legs in pairs** in the sense of the proofs: of the
legs that the involution moves. -/
theorem contract_eq_joinLegsCls {R : Type*} [CommRing R] (c : R) (x : Space R L) :
    Space.legged R _ (Space.contract R c m hm x) =
      joinLegsCls R c (moved_involutive hm) (moved_ne hm)
        (mapLegsCls R (split m) (Space.legged R L x)) := by
  have h1 := congrArg (Space.legged R _) (Space.contract_relabelLegs R c (split m) hm
    (extend_extend (moved_involutive hm)) (extend_split hm) x)
  rw [legged_contract (moved_involutive hm) (moved_ne hm), Space.legged_relabelLegs,
    Space.legged_relabelLegs] at h1
  have h2 : (split m).subtypeEquiv (Diagram.fixed_iff_of_comm _ (extend_split hm)) =
      remaining (moved_ne hm) {l // m l = l} :=
    Equiv.ext fun l => Subtype.ext (split_of_eq l.2)
  rw [h2] at h1
  have h3 := congrArg (mapLegsCls R (remaining (moved_ne hm) {l // m l = l}).symm) h1
  rw [mapLegsCls_trans, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl,
    mapLegsCls_refl] at h3
  exact h3.symm

end Split

end Published2.Links.JoinLegs
