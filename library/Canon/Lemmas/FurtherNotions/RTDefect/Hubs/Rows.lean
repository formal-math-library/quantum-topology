/-
Rows of hubs.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Bend
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Duals
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Nets

/-!
# Rows of hubs

Hubs that follow each other along a row are joined one after the other.  A morphism between two rows
becomes a state of one row if the objects of the lower row are moved to the left end of the upper
row.

## Main definitions

* `FurtherNotions.RTDefect.RowHub D A`: hubs with edges behind the row and in front of it.
* `FurtherNotions.RTDefect.RowHub.attach`: two of them side by side.
* `FurtherNotions.RTDefect.RowHub.dual`: a part of the lower row at the left end of the upper one.

## Main results

* `FurtherNotions.RTDefect.RowHub.joinSteps_foldr`: the hubs of a row are joined.
* `FurtherNotions.RTDefect.RowHub.exists_bend_circle`: morphisms between two rows as states.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- A part of a row on a sphere: its object with the ends of the edges behind the row, from the
right to the left, and those in front of it, from the left to the right. -/
structure RowHub (D : Type*) {W : Type w} (A : W → B) where
  /-- The object. -/
  obj : B
  /-- The ends of the edges behind the row. -/
  back : List D
  /-- The ends of the edges in front of it. -/
  front : List D
  /-- What the walls do at these ends. -/
  act : D → ∀ i, A i ⊗ obj ⟶ obj

namespace RowHub

variable {D : Type*} {W : Type w} {A : W → B}

/-- The ends in their order around the part. -/
@[simps]
def hub (F : RowHub D A) : Hub D A where
  obj := F.obj
  ends := F.back ++ F.front
  act := F.act

variable [BraidedCategory B]

open Classical in
/-- The next part on the left.  Strands from the left pass it behind or in front. -/
@[simps]
def attach (F G : RowHub D A) : RowHub D A where
  obj := F.obj ⊗ G.obj
  back := G.back ++ F.back
  front := F.front ++ G.front
  act x i := if x ∈ F.back ++ F.front then actFirst G.obj (F.act x i)
    else passOne (decide (x ∈ G.back)) F.obj (G.act x i)

/-- Two parts of a row that follow each other are joined by an edge. -/
def Touches {V : Type*} {A : W → B} (F G : RowHub (V × V) A) : Prop :=
  ∃ x, F.front.getLast? = some x ∧ G.front.head? = some x.swap

/-- Parts of a row that follow each other are joined. -/
theorem joinStep_attach {V : Type*} {A : W → B} {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ)
    {F G : RowHub (V × V) A} (h : F.Touches G)
    (hd : (F.back ++ F.front).Disjoint (G.back ++ G.front)) (hG : G.back.Disjoint G.front)
    (R : Multiset (Quotient (Hub.turnedSetoid θ (V × V) A))) :
    Hub.JoinStep θ (Quotient.mk _ F.hub ::ₘ Quotient.mk _ G.hub ::ₘ R)
      (Quotient.mk _ (F.attach G).hub ::ₘ R) := by
  classical
  obtain ⟨x, hF, hx⟩ := h
  let G' : Hub (V × V) A := ⟨G.obj, G.front ++ G.back, fun x i =>
    if x ∈ G.back then conjAct (turnIso θ G.obj) (G.act x i) else G.act x i⟩
  have h₁ : Hub.IsTurnedBy θ G.back G.front G.hub G' :=
    ⟨rfl, rfl, Iso.refl _, fun x hx i => (if_neg fun h => hG h hx).trans (conjAct_refl _).symm,
      fun x hx i => (if_pos hx).trans (conjAct_refl _).symm⟩
  have h₂ : Hub.IsTurned θ (F.attach G).hub (F.hub.join G') := by
    refine ⟨G.back, F.back ++ F.front ++ G.front, by simp, by simp [Hub.join, G'], Iso.refl _,
      fun x hx i => .trans ?_ (conjAct_refl _).symm, fun x hx i => .trans ?_ (conjAct_refl _).symm⟩
    · by_cases h : x ∈ F.back ++ F.front
      · exact (if_pos h).trans (if_pos h).symm
      · have hx' : x ∉ G.back := fun h' => hG h' ((List.mem_append.1 hx).resolve_left h)
        refine (if_neg h).trans (((if_neg h).trans ?_).symm)
        simp only [G', hx', if_false, decide_false]
        rfl
    · have h : x ∉ F.back ++ F.front := fun h => hd h (List.mem_append_left _ hx)
      refine (if_neg h).trans (.trans ?_ (congrArg (conjAct _) (if_neg h)).symm)
      simp only [G', hx, if_true, decide_true]
      exact (conjAct_turnIso_passOne hθ _).symm
  have h₃ : (Quotient.mk (Hub.turnedSetoid θ (V × V) A) G.hub) = Quotient.mk _ G' :=
    Quotient.sound ⟨_, _, h₁⟩
  have h₄ : (Quotient.mk (Hub.turnedSetoid θ (V × V) A) (F.attach G).hub) =
    Quotient.mk _ (F.hub.join G') := Quotient.sound h₂
  rw [h₃, h₄]
  exact .intro _ _ x R (by simp [hF]) (by simp [G', hx])

/-- The ends at a row are those of its parts. -/
theorem perm_foldr {G : RowHub D A} : ∀ l : List (RowHub D A),
    ((l.foldr attach G).back ++ (l.foldr attach G).front).Perm
      ((l ++ [G]).flatMap fun F => F.back ++ F.front)
  | [] => by simp
  | F :: l => by
    have ih := perm_foldr (G := G) l
    simp only [List.foldr_cons, attach_back, attach_front, List.cons_append, List.flatMap_cons]
    refine .trans ?_ (ih.append_left _)
    rw [List.append_assoc, ← List.append_assoc F.back]
    exact List.perm_append_comm_assoc _ _ _

/-- The first end in front of a row. -/
theorem head_foldr {G : RowHub D A} {x : D} : ∀ {l : List (RowHub D A)},
    (∃ F, (l ++ [G]).head? = some F ∧ F.front.head? = some x) →
      (l.foldr attach G).front.head? = some x
  | [], h => by simpa using h
  | F :: l, h => by
    have h : F.front.head? = some x := by simpa using h
    simp [h]

/-- The parts of a row are joined one after the other, from the right to the left. -/
theorem joinSteps_foldr {V : Type*} {A : W → B} {θ : 𝟭 B ≅ 𝟭 B} (hθ : IsTwist θ)
    {G : RowHub (V × V) A} : ∀ {l : List (RowHub (V × V) A)}, (l ++ [G]).IsChain Touches →
    ((l ++ [G]).flatMap fun F => F.back ++ F.front).Nodup →
    ∀ R : Multiset (Quotient (Hub.turnedSetoid θ (V × V) A)),
      Relation.ReflTransGen (Hub.JoinStep θ)
        (.ofList ((l ++ [G]).map fun F => Quotient.mk (Hub.turnedSetoid θ (V × V) A) F.hub) + R)
        (Quotient.mk _ (l.foldr attach G).hub ::ₘ R)
  | [], _, _, R => .refl
  | F :: l, h, hn, R => by
    rw [List.cons_append, List.flatMap_cons, List.nodup_append'] at hn
    obtain ⟨-, hn, hd⟩ := hn
    have hp := perm_foldr (G := G) l
    have ih := joinSteps_foldr hθ (l := l) h.tail hn (Quotient.mk _ F.hub ::ₘ R)
    have ht : F.Touches (l.foldr attach G) := by
      obtain ⟨F', hF'⟩ : ∃ F', (l ++ [G]).head? = some F' := by
        cases l <;> exact ⟨_, rfl⟩
      obtain ⟨x, hx, hx'⟩ := (List.isChain_cons.1 h).1 F' hF'
      exact ⟨x, hx, head_foldr ⟨F', hF', hx'⟩⟩
    have := joinStep_attach hθ ht (fun x hx hx' => hd hx (hp.mem_iff.1 hx'))
      (List.disjoint_of_nodup_append (hp.nodup_iff.2 hn)) R
    refine .tail ?_ this
    rw [Multiset.cons_swap]
    rw [Multiset.add_cons] at ih
    exact (congrArg (Relation.ReflTransGen _ · _) (Multiset.cons_add _ _ _)).mpr ih

/-- The ends behind a row or in front of it. -/
def side (F : RowHub D A) (behind : Bool) : List D :=
  if behind then F.back else F.front

omit [BraidedCategory B] in
theorem mem_of_mem_side {F : RowHub D A} {b : Bool} {x : D} (h : x ∈ F.side b) :
    x ∈ F.back ++ F.front := by
  cases b
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ h

theorem side_attach {F G : RowHub D A} {b : Bool} {x : D} :
    x ∈ (F.attach G).side b ↔ x ∈ F.side b ∨ x ∈ G.side b := by
  cases b <;> simp [side, or_comm]

theorem attach_act_left {F G : RowHub D A} {b : Bool} {x : D} (h : x ∈ F.side b) (i : W) :
    (F.attach G).act x i = actFirst G.obj (F.act x i) :=
  if_pos (mem_of_mem_side h)

theorem attach_act_right {F G : RowHub D A} (hd : (F.back ++ F.front).Disjoint (G.back ++ G.front))
    (hG : G.back.Disjoint G.front) {b : Bool} {x : D} (h : x ∈ G.side b) (i : W) :
    (F.attach G).act x i = passOne b F.obj (G.act x i) := by
  refine (if_neg fun h' => hd h' (mem_of_mem_side h)).trans ?_
  have hb : x ∈ G.back ↔ b = true := by
    cases b
    · exact iff_of_false (fun h' => hG h' h) (by simp)
    · exact iff_of_true h rfl
  exact congrArg (passOne · F.obj (G.act x i)) (by simp [hb])

theorem mem_side_foldr {G : RowHub D A} {b : Bool} {x : D} : ∀ {l : List (RowHub D A)},
    x ∈ (l.foldr attach G).side b ↔ ∃ F ∈ l ++ [G], x ∈ F.side b
  | [] => by simp
  | F :: l => by simp [side_attach, mem_side_foldr (l := l)]

/-- The parts of a row keep the order of their ends. -/
theorem side_sublist_foldr {F G : RowHub D A} {b : Bool} : ∀ {l : List (RowHub D A)},
    F ∈ l ++ [G] → (F.side b).Sublist ((l.foldr attach G).side b)
  | [], h => by
    obtain rfl : F = G := by simpa using h
    exact .refl _
  | F' :: l, h => by
    rcases List.mem_cons.1 h with rfl | h
    · cases b
      exacts [List.sublist_append_left _ _, List.sublist_append_right _ _]
    · refine (side_sublist_foldr h).trans ?_
      cases b
      exacts [List.sublist_append_right _ _, List.sublist_append_left _ _]

/-- In a row the ends behind it are listed from the right to the left and those in front of it from
the left to the right. -/
theorem pairwise_foldr {G : RowHub D A} {z : D → ℤ} : ∀ {l : List (RowHub D A)},
    (∀ F ∈ l ++ [G], ∀ x ∈ F.back ++ F.front, ∀ y ∈ F.back ++ F.front, z x = z y) →
    ((l ++ [G]).Pairwise fun F F' =>
      ∀ x ∈ F.back ++ F.front, ∀ y ∈ F'.back ++ F'.front, z x < z y) →
    (l.foldr attach G).back.Pairwise (fun x y => z y ≤ z x) ∧
      (l.foldr attach G).front.Pairwise fun x y => z x ≤ z y
  | [], h, _ => by
    have h := h G (by simp)
    exact ⟨List.pairwise_of_forall_mem_list fun x hx y hy =>
        (h y (List.mem_append_left _ hy) x (List.mem_append_left _ hx)).le,
      List.pairwise_of_forall_mem_list fun x hx y hy =>
        (h x (List.mem_append_right _ hx) y (List.mem_append_right _ hy)).le⟩
  | F :: l, h, h' => by
    have ih := pairwise_foldr (G := G) (l := l) (fun F' hF' => h F' (by simp [hF'])) h'.tail
    have h₁ := (List.pairwise_cons.1 h').1
    have hF := h F (by simp)
    have key {b : Bool} {x y : D} (hx : x ∈ F.back ++ F.front)
        (hy : y ∈ (l.foldr attach G).side b) : z x ≤ z y := by
      obtain ⟨F', hF', hy⟩ := mem_side_foldr.1 hy
      exact (h₁ F' hF' x hx y (mem_of_mem_side hy)).le
    refine ⟨List.pairwise_append.2 ⟨ih.1, List.pairwise_of_forall_mem_list fun x hx y hy =>
        (hF y (by simp [hy]) x (by simp [hx])).le, fun x hx y hy =>
          key (b := true) (by simp [hy]) hx⟩,
      List.pairwise_append.2 ⟨List.pairwise_of_forall_mem_list fun x hx y hy =>
        (hF x (by simp [hx]) y (by simp [hy])).le, ih.2, fun x hx y hy =>
          key (b := false) (by simp [hx]) hy⟩⟩

/-- The walls act on a row by strands that pass along it. -/
theorem exists_iso_foldr {G : RowHub D A} (e : 𝟙_ B ≅ G.obj) : ∀ {n : ℕ} {F : Fin n → RowHub D A},
    ((List.ofFn F ++ [G]).flatMap fun F => F.back ++ F.front).Nodup →
    ∃ f : orderedTensor (fun i => (F i).obj) ≅ ((List.ofFn F).foldr attach G).obj,
      ∀ b i, ∀ x ∈ (F i).side b, ∀ w, ((List.ofFn F).foldr attach G).act x w =
        conjAct f (passAlong b (fun i => (F i).obj) i ((F i).act x w))
  | 0, _, _ => ⟨e, fun _ i => i.elim0⟩
  | n + 1, F, hn => by
    rw [List.ofFn_succ]
    rw [List.ofFn_succ, List.cons_append, List.flatMap_cons, List.nodup_append'] at hn
    obtain ⟨f, hf⟩ := exists_iso_foldr e hn.2.1
    have hp := perm_foldr (G := G) (List.ofFn fun i => F i.succ)
    refine ⟨whiskerLeftIso (F 0).obj f, fun b i x hx w => ?_⟩
    induction i using Fin.cases with
    | zero => exact (attach_act_left hx w).trans (conjAct_actFirst_right f _).symm
    | succ i =>
      refine (attach_act_right (fun x hx hx' => hn.2.2 hx (hp.mem_iff.1 hx'))
        (List.disjoint_of_nodup_append (hp.nodup_iff.2 hn.2.1)) (mem_side_foldr.2
          ⟨F i.succ, by simp, hx⟩) w).trans ?_
      rw [hf b i x hx w]
      exact (conjAct_passOne b f _).symm

section Dual

variable [LeftRigidCategory B] (θ : 𝟭 B ≅ 𝟭 B) (σ : D → ℤˣ)

open Classical in
/-- A part of the lower row after it has been moved to the left end of the upper one.  Strands
behind the row act on the dual object after a full turn. -/
@[simps]
def dual (F : RowHub D A) : RowHub D A where
  obj := (ᘁF.obj : B)
  back := F.back
  front := F.front
  act x i := dualAct θ (-σ x)
    (if x ∈ F.back then conjAct (turnIso θ F.obj) (F.act x i) else F.act x i)

/-- The turn of a strand of the lower row that makes up for that of its dual. -/
def dualTurn (b : Bool) (s : ℤˣ) (Z : B) : Z ⟶ Z :=
  if b then if -s = -1 then θ.hom.app Z else 𝟙 Z else if -s = 1 then θ.inv.app Z else 𝟙 Z

variable {θ σ}

/-- A strand that is joined to the dual object. -/
theorem coevaluation_dual (hθ : IsTwist θ) {F : RowHub D A} (hF : F.back.Disjoint F.front)
    {b : Bool} {x : D} (hx : x ∈ F.side b) (i : W) :
    A i ◁ η_ (ᘁF.obj : B) F.obj ≫ actFirst F.obj ((F.dual θ σ).act x i) =
      dualTurn θ b (σ x) (A i) ▷ 𝟙_ B ≫ A i ◁ η_ (ᘁF.obj : B) F.obj ≫
        passOne b (ᘁF.obj : B) (F.act x i) := by
  cases b
  · have h : x ∉ F.back := fun h => hF h hx
    rw [dual_act, if_neg h]
    exact coevaluation_dualAct _
  · have h : x ∈ F.back := hx
    rw [dual_act, if_pos h]
    exact coevaluation_dualAct_turn hθ _

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B]

/-- `bend` as a linear map. -/
def bendEquiv (X L M : B) : (X ⊗ L ⟶ M) ≃ₗ[k] (L ⟶ (ᘁX : B) ⊗ M) where
  __ := tensorLeftHomEquiv L (ᘁX : B) X M
  map_add' f g := by simp [tensorLeftHomEquiv]
  map_smul' c f := by simp [tensorLeftHomEquiv]

/-- The objects of the lower row can be moved to the upper one, one after the other. -/
theorem exists_bend_row (hθ : IsTwist θ) : ∀ {n : ℕ} {F : Fin n → RowHub D A} {M : RowHub D A},
    (((List.ofFn F).flatMap fun F => F.back ++ F.front) ++ (M.back ++ M.front)).Nodup →
    let T := (List.ofFn F).foldl (fun G F => (F.dual θ σ).attach G) M
    ∃ Φ : (orderedTensor (fun i => (F i).obj) ⟶ M.obj) ≃ₗ[k] (𝟙_ B ⟶ T.obj), ∀ b w,
      ∃ Ψ : (A w ⊗ orderedTensor (fun i => (F i).obj) ⟶ M.obj) → (A w ⟶ T.obj),
        Function.Injective Ψ ∧ (∀ t g, Ψ (t ▷ _ ≫ g) = t ≫ Ψ g) ∧ ∀ f,
          (∀ x ∈ M.side b, Ψ (A w ◁ f ≫ M.act x w) = strandOn (Φ f) (T.act x w)) ∧
          ∀ i, ∀ x ∈ (F i).side b, Ψ (dualTurn θ b (σ x) (A w) ▷ _ ≫
              passAlong b (fun i => (F i).obj) i ((F i).act x w) ≫ f) =
            strandOn (Φ f) (T.act x w)
  | 0, F, M, _ => by
    refine ⟨.refl k _, fun b w => ⟨fun g => (ρ_ (A w)).inv ≫ g, fun g g' h => ?_, fun t g => ?_,
      fun f => ⟨fun x hx => rfl, fun i => i.elim0⟩⟩⟩
    · exact (cancel_epi (ρ_ (A w)).inv).1 h
    · exact rightUnitor_inv_naturality_assoc t g |>.symm
  | n + 1, F, M, hn => by
    rw [List.ofFn_succ]
    rw [List.ofFn_succ, List.flatMap_cons] at hn
    let M' := ((F 0).dual θ σ).attach M
    have hp : (((F 0).back ++ (F 0).front ++ (List.ofFn fun i => F i.succ).flatMap
          fun F => F.back ++ F.front) ++ (M.back ++ M.front)).Perm
        (((List.ofFn fun i => F i.succ).flatMap fun F => F.back ++ F.front) ++
          (M'.back ++ M'.front)) := by
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, M', attach_back, attach_front, dual_back, dual_front]
      abel
    obtain ⟨Φ, h⟩ := exists_bend_row (M := M') hθ (hp.nodup_iff.1 hn)
    refine ⟨(bendEquiv k _ _ _).trans Φ, fun b w => ?_⟩
    obtain ⟨Ψ, h₁, h₂, h₃⟩ := h b w
    have hF : (F 0).back.Disjoint (F 0).front :=
      List.disjoint_of_nodup_append (hn.sublist (by simp [List.append_assoc]))
    have hd : ((F 0).back ++ (F 0).front).Disjoint (M.back ++ M.front) := fun x hx hx' =>
      List.disjoint_of_nodup_append hn (List.mem_append_left _ hx) hx'
    have hM : M.back.Disjoint M.front :=
      List.disjoint_of_nodup_append (hn.sublist (List.sublist_append_right _ _))
    refine ⟨fun g => Ψ (bendStrand (X := (F 0).obj) (ᘁ(F 0).obj : B) b g),
      h₁.comp (bendStrand_injective b), fun t g => ?_,
      fun f => ⟨fun x hx => ?_, fun i x hx => ?_⟩⟩
    · exact (congrArg Ψ (bendStrand_comp (X := (F 0).obj) (Y := (ᘁ(F 0).obj : B)) b t g)).trans
        (h₂ _ _)
    · refine (congrArg Ψ ?_).trans ((h₃ (bendEquiv k _ _ _ f)).1 x (side_attach.2 (.inr hx)))
      refine (bendStrand_comp_right (X := (F 0).obj) (Y := (ᘁ(F 0).obj : B)) b f _).trans ?_
      exact congrArg (_ ≫ ·) (attach_act_right (F := (F 0).dual θ σ) hd hM hx w).symm
    · induction i using Fin.cases with
      | zero =>
        refine (congrArg Ψ ?_).trans ((h₃ (bendEquiv k _ _ _ f)).1 x (side_attach.2 (.inl hx)))
        refine (bendStrand_actFirst (X := (F 0).obj) b f (coevaluation_dual hθ hF hx w)).trans ?_
        exact congrArg (_ ≫ ·) (attach_act_left (F := (F 0).dual θ σ) (b := b) hx w).symm
      | succ i =>
        refine (congrArg Ψ ?_).trans ((h₃ (bendEquiv k _ _ _ f)).2 i x hx)
        refine (bendStrand_comp (X := (F 0).obj) (Y := (ᘁ(F 0).obj : B)) b _ _).trans
          (congrArg (_ ≫ ·) ?_)
        exact bendStrand_passOne (X := (F 0).obj) (Y := (ᘁ(F 0).obj : B)) b f _

/-- Morphisms between two rows are states of the circle. -/
theorem exists_bend_circle (hθ : IsTwist θ) {n : Bool → ℕ} {F : ∀ b, Fin (n b) → RowHub D A}
    {G G' : RowHub D A} (e : 𝟙_ B ≅ G.obj) (e' : 𝟙_ B ≅ G'.obj)
    (hn : (((List.ofFn fun i => (F false i).dual θ σ).reverse ++ G :: List.ofFn (F true) ++
      [G']).flatMap fun F => F.back ++ F.front).Nodup) :
    let T := ((List.ofFn fun i => (F false i).dual θ σ).reverse ++ G ::
      List.ofFn (F true)).foldr attach G'
    ∃ (M : B) (e : orderedTensor (fun i => (F true i).obj) ≅ M)
      (Φ : (orderedTensor (fun i => (F false i).obj) ⟶ orderedTensor fun i => (F true i).obj) ≃ₗ[k]
        (𝟙_ B ⟶ T.obj)), ∀ behind w,
      ∃ Ψ : (A w ⊗ orderedTensor (fun i => (F false i).obj) ⟶ M) → (A w ⟶ T.obj),
        Function.Injective Ψ ∧ (∀ t g, Ψ (t ▷ _ ≫ g) = t ≫ Ψ g) ∧
          ∀ f b i, ∀ x ∈ (F b i).side behind, strandOn (Φ f) (T.act x w) =
            Ψ ((if b then 𝟙 _ else dualTurn θ behind (σ x) _) ▷ _ ≫
              withStrand (X := fun b i => (F b i).obj) f behind b i ((F b i).act x w) ≫ e.hom) := by
  let R := (List.ofFn (F true)).foldr attach G'
  let M := G.attach R
  have h₀ : (List.ofFn fun i => (F false i).dual θ σ) = (List.ofFn (F false)).map (dual θ σ) :=
    (List.map_ofFn (f := F false) (g := dual θ σ)).symm
  rw [List.append_assoc, List.flatMap_append, h₀] at hn
  suffices H : ∀ T, T = (List.ofFn (F false)).foldl (fun G F => (F.dual θ σ).attach G) M →
      ∃ (M : B) (e : orderedTensor (fun i => (F true i).obj) ≅ M)
      (Φ : (orderedTensor (fun i => (F false i).obj) ⟶ orderedTensor fun i => (F true i).obj) ≃ₗ[k]
        (𝟙_ B ⟶ T.obj)), ∀ behind w,
      ∃ Ψ : (A w ⊗ orderedTensor (fun i => (F false i).obj) ⟶ M) → (A w ⟶ T.obj),
        Function.Injective Ψ ∧ (∀ t g, Ψ (t ▷ _ ≫ g) = t ≫ Ψ g) ∧
          ∀ f b i, ∀ x ∈ (F b i).side behind, strandOn (Φ f) (T.act x w) =
            Ψ ((if b then 𝟙 _ else dualTurn θ behind (σ x) _) ▷ _ ≫
              withStrand (X := fun b i => (F b i).obj) f behind b i ((F b i).act x w) ≫ e.hom) by
    refine H _ ?_
    rw [List.foldr_append, List.foldr_reverse, h₀, List.foldl_map]
    rfl
  rintro _ rfl
  have hp : ((List.ofFn (F false)).flatMap (fun F => F.back ++ F.front) ++
      (M.back ++ M.front)).Nodup := by
    refine (List.Perm.append ?_ (perm_foldr (G := G') (G :: List.ofFn (F true)))).nodup_iff.2 hn
    refine .trans ?_ (List.Perm.flatMap_right _ (List.reverse_perm _).symm)
    rw [List.flatMap_map]
    rfl
  have hn := (List.nodup_append'.1 hn).2.1
  rw [List.cons_append, List.flatMap_cons, List.nodup_append'] at hn
  have hR := perm_foldr (G := G') (List.ofFn (F true))
  obtain ⟨Φ, hΦ⟩ := exists_bend_row k (σ := σ) hθ hp
  obtain ⟨f₀, hf₀⟩ := exists_iso_foldr e' hn.2.1
  let e₁ : orderedTensor (fun i => (F true i).obj) ≅ M.obj :=
    f₀ ≪≫ (λ_ R.obj).symm ≪≫ whiskerRightIso e R.obj
  have key (b : Bool) {X Y Z : B} (f : X ≅ Y) (a : Z ⊗ X ⟶ X) :
      conjAct (f ≪≫ (λ_ Y).symm ≪≫ whiskerRightIso e Y) a = passOne b G.obj (conjAct f a) := by
    rw [conjAct_trans, conjAct_trans, conjAct_leftUnitor b, conjAct_passOne_left]
  have hM {b : Bool} {i : Fin (n true)} {x : D} (hx : x ∈ (F true i).side b) (w : W) : M.act x w =
      conjAct e₁ (passAlong b (fun i => (F true i).obj) i ((F true i).act x w)) := by
    refine (attach_act_right (fun x hx hx' => hn.2.2 hx (hR.mem_iff.1 hx'))
      (List.disjoint_of_nodup_append (hR.nodup_iff.2 hn.2.1)) (mem_side_foldr.2
        ⟨F true i, by simp, hx⟩) w).trans ?_
    exact (congrArg _ (hf₀ b i x hx w)).trans (key b f₀ _).symm
  refine ⟨M.obj, e₁, (Linear.homCongr k (Iso.refl _) e₁).trans Φ, fun behind w => ?_⟩
  obtain ⟨Ψ, h₁, h₂, h₃⟩ := hΦ behind w
  refine ⟨Ψ, h₁, h₂, fun f b i x hx => ?_⟩
  have hf : Linear.homCongr k (Iso.refl _) e₁ f = f ≫ e₁.hom :=
    (Linear.homCongr_apply k _ _ _).trans (congrArg (· ≫ _) (Category.id_comp f))
  rw [LinearEquiv.trans_apply, hf]
  cases b
  · refine ((h₃ (f ≫ e₁.hom)).2 i x hx).symm.trans (congrArg Ψ ?_)
    simp [withStrand]
  · refine ((h₃ (f ≫ e₁.hom)).1 x (side_attach.2 (.inr (mem_side_foldr.2
      ⟨F true i, by simp, hx⟩)))).symm.trans (congrArg Ψ ?_)
    rw [hM hx]
    simp [withStrand, conjAct, ← MonoidalCategory.whiskerLeft_comp_assoc]

end Dual

end RowHub

end FurtherNotions.RTDefect

end
