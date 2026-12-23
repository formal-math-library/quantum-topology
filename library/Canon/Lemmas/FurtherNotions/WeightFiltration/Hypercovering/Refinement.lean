/-
Common refinements of hypercoverings.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Cover.SmoothCover
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Basic
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Sum

/-!
# Common refinements of hypercoverings

Hypercoverings by smooth projective varieties are built level by level: a level is a smooth cover of
the variety of the families of points of the level before that are to be the faces of a point.  Such
a cover may contain given smooth varieties over it and may lie over given hypercoverings.

## Main results

* `FurtherNotions.WeightFiltration.exists_isHypercovering_of_hom`: finitely many truncated
  semi-simplicial smooth projective varieties over `Z` map to one hypercovering.
* `FurtherNotions.WeightFiltration.exists_isHypercovering_of_isHypercovering`: finitely many
  hypercoverings have a common refinement.
-/

open Module Module.Grassmannian Set Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- A smooth projective variety `S` and finitely many further ones: their disjoint union, with its
universal property. -/
theorem exists_coproduct {P : Type} [Finite P] (S : SmoothProjectiveVariety)
    (Y : P → SmoothProjectiveVariety) : ∃ (S' : SmoothProjectiveVariety) (i : S.points → S'.points)
      (j : ∀ h, (Y h).points → S'.points), IsRegularPairMap _ _ i ∧
      (∀ h, IsRegularPairMap _ _ (j h)) ∧ (∀ x, (∃ y, i y = x) ∨ ∃ h y, j h y = x) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
        {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} (g : S.points → T)
        (g' : ∀ h, (Y h).points → T), IsRegularPairMap _ _ g → (∀ h, IsRegularPairMap _ _ (g' h)) →
          Continuous g → (∀ h, Continuous (g' h)) → ∃ G : S'.points → T, IsRegularPairMap _ _ G ∧
            Continuous G ∧ (∀ x, G (i x) = g x) ∧ ∀ h x, G (j h x) = g' h x := by
  induction P using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨S', i, j, hi, hj, hS', huniv⟩ := ih fun h => Y (e h)
    let F := fun h => (Y h).points → S'.points
    let j' := Equiv.piCongrLeft F e j
    have hj' : ∀ h, j' (e h) = j h := Equiv.piCongrLeft_apply_apply F e j
    refine ⟨S', i, j', hi, e.surjective.forall.2 fun h => hj' h ▸ hj h, fun x => (hS' x).imp_right
      fun ⟨h, y, hy⟩ => ⟨e h, y, (congrFun (hj' h) y).trans hy⟩, fun g g' hg hg' hcg hcg' => ?_⟩
    obtain ⟨G, hG, hcG, hGi, hGj⟩ := huniv g (fun h => g' (e h)) hg (fun h => hg' (e h)) hcg
      fun h => hcg' (e h)
    exact ⟨G, hG, hcG, hGi, e.surjective.forall.2 fun h x => by rw [hj', hGj]⟩
  | h_empty =>
    exact ⟨S, id, fun h => h.elim, isRegularPairMap_inclusion subset_rfl, fun h => h.elim,
      fun x => Or.inl ⟨x, rfl⟩, fun g _ hg _ hcg _ => ⟨g, hg, hcg, fun _ => rfl, fun h => h.elim⟩⟩
  | h_option ih =>
    obtain ⟨S', i, j, hi, hj, hS', huniv⟩ := ih fun h => Y (some h)
    have hinl := isRegularPairMap_sumHomeo_inl S' (Y none)
    refine ⟨sum S' (Y none), fun x => sumHomeo S' (Y none) (Sum.inl (i x)), fun h => match h with
      | none => fun x => sumHomeo S' (Y none) (Sum.inr x)
      | some h => fun x => sumHomeo S' (Y none) (Sum.inl (j h x)),
      isRegularPairMap_comp hinl hi, fun h => match h with
      | none => isRegularPairMap_sumHomeo_inr S' (Y none)
      | some h => isRegularPairMap_comp hinl (hj h), fun x => ?_, fun g g' hg hg' hcg hcg' => ?_⟩
    · obtain ⟨x | x, rfl⟩ := (sumHomeo S' (Y none)).surjective x
      · rcases hS' x with ⟨y, rfl⟩ | ⟨h, y, rfl⟩
        · exact Or.inl ⟨y, rfl⟩
        · exact Or.inr ⟨some h, y, rfl⟩
      · exact Or.inr ⟨none, x, rfl⟩
    · obtain ⟨G, hG, hcG, hGi, hGj⟩ := huniv g (fun h => g' (some h)) hg (fun h => hg' (some h)) hcg
        fun h => hcg' (some h)
      refine ⟨Sum.elim G (g' none) ∘ (sumHomeo S' (Y none)).symm, isRegularPairMap_sum_iff.2 ?_,
        (hcG.sumElim (hcg' none)).comp (sumHomeo S' (Y none)).symm.continuous, fun x => ?_,
        fun h x => ?_⟩
      · simpa using ⟨hG, hg' none⟩
      · simp [hGi]
      · cases h <;> simp [hGj]

/-- A closed locus has a smooth cover that contains finitely many given smooth varieties over it. -/
theorem IsClosedLocus.exists_cover_extend {P : Type} [Finite P] {ι : Type} [Fintype ι]
    [DecidableEq ι] {X : ι → SmoothProjectiveVariety} {R : Set (∀ i, (X i).points)}
    (hR : IsClosedLocus X R) (Y : P → SmoothProjectiveVariety)
    (ρ : ∀ h i, (Y h).points → (X i).points) (hρ : ∀ h i, IsRegularPairMap _ _ (ρ h i))
    (hρR : ∀ h y, (fun i => ρ h i y) ∈ R) :
    ∃ (S : SmoothProjectiveVariety) (π : ∀ i, S.points → (X i).points)
      (j : ∀ h, (Y h).points → S.points), (∀ i, IsRegularPairMap _ _ (π i)) ∧
      (∀ h, IsRegularPairMap _ _ (j h)) ∧ (∀ h i y, π i (j h y) = ρ h i y) ∧
      (∀ x, (fun i => π i x) ∈ R) ∧ ∀ z ∈ R, ∃ x, ∀ i, π i x = z i := by
  obtain ⟨S, π, hπ, hcπ, hrange⟩ := hR.exists_cover
  obtain ⟨S', i, j, hi, hj, hS', huniv⟩ := exists_coproduct S Y
  choose G hG _ hGi hGj using fun k => huniv (π k) (fun h => ρ h k) (hπ k) (fun h => hρ h k)
    (hcπ k) fun h => FurtherTheory.continuous_of_isRegularPairMap (hρ h k)
  refine ⟨S', G, j, hG, hj, fun h k y => hGj k h y, fun x => ?_, fun z hz => ?_⟩
  · rcases hS' x with ⟨y, rfl⟩ | ⟨h, y, rfl⟩
    · simp only [hGi]
      exact hrange ▸ mem_range_self y
    · simp only [hGj]
      exact hρR h y
  · rw [← hrange] at hz
    obtain ⟨s, rfl⟩ := hz
    exact ⟨i s, fun k => hGi k s⟩

/-- An intersection of two closed loci is closed. -/
theorem IsClosedLocus.inter {ι : Type} [Fintype ι] [DecidableEq ι]
    {Y : ι → SmoothProjectiveVariety} {R R' : Set (∀ i, (Y i).points)} (hR : IsClosedLocus Y R)
    (hR' : IsClosedLocus Y R') : IsClosedLocus Y (R ∩ R') := by
  rw [inter_eq_iInter]
  exact isClosedLocus_iInter fun b => b.rec hR' hR

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {m : ℕ}

section Level

variable {κ : Type} (X : κ → SmoothTruncation Z m) {δ : Type} {r : δ → ℕ} {hr : ∀ d, r d ≤ m}
  {D : ∀ d, SmoothTruncation Z (r d)} (f : ∀ k d, TruncationHom (hr d) (D d) (X k))

/-- One level of a hypercovering between the truncations `D d` and the hypercoverings `X k`, with
the set of the families of its points that are to be the faces of a point of the next level. -/
structure Level (p : ℕ) where
  /-- The variety. -/
  obj : SmoothProjectiveVariety
  /-- The map to `Z`. -/
  toBase : obj.points → Z
  isRegular_toBase : IsRegularPairMap _ _ toBase
  continuous_toBase : Continuous toBase
  /-- The families that are to be the faces of a point. -/
  matching : Set (Fin (p + 2) → obj.points)
  isClosedLocus : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Y : ι → SmoothProjectiveVariety)
    (e : Fin (p + 2) → ι) (q : ∀ i, (Y (e i)).points → obj.points),
      (∀ i, IsRegularPairMap _ _ (q i)) → IsClosedLocus Y {z | (fun i => q i (z (e i))) ∈ matching}
  toBase_eq : ∀ y ∈ matching, ∀ i j, toBase (y i) = toBase (y j)
  /-- The maps to the given hypercoverings. -/
  proj : ∀ (k : κ) (hp : p < m), obj.points → ((X k).obj ⟨p, hp⟩).points
  isRegular_proj : ∀ k hp, IsRegularPairMap _ _ (proj k hp)
  toBase_proj : ∀ k hp x, (X k).toBase ⟨p, hp⟩ (proj k hp x) = toBase x
  isMatching_proj : ∀ k hp, ∀ y ∈ matching, IsMatching (X k) p hp fun i => proj k hp (y i)
  /-- The maps from the given truncations. -/
  incl : ∀ (d : δ) (hp : p < r d), ((D d).obj ⟨p, hp⟩).points → obj.points
  isRegular_incl : ∀ d hp, IsRegularPairMap _ _ (incl d hp)
  toBase_incl : ∀ d hp x, toBase (incl d hp x) = (D d).toBase ⟨p, hp⟩ x
  incl_mem : ∀ d (hp : p + 1 < r d) x,
    (fun i => incl d (Nat.lt_of_succ_lt hp) ((D d).face p hp i x)) ∈ matching
  proj_incl : ∀ k d hp x, proj k (hp.trans_le (hr d)) (incl d hp x) = (f k d).toFun p hp x

variable {X f}

/-- A level over the level `s`, with its face maps. -/
structure Level.Next {p : ℕ} (s : Level X f p) where
  /-- The next level. -/
  next : Level X f (p + 1)
  /-- The face maps. -/
  face : Fin (p + 2) → next.obj.points → s.obj.points
  isRegular_face : ∀ i, IsRegularPairMap _ _ (face i)
  toBase_face : ∀ i x, s.toBase (face i x) = next.toBase x
  mem_matching : ∀ y, y ∈ next.matching ↔
    ∀ i j : Fin (p + 2), i ≤ j → face i (y j.succ) = face j (y i.castSucc)
  face_mem : ∀ x, (fun i => face i x) ∈ s.matching
  exists_face_eq : ∀ y ∈ s.matching, ∃ x, ∀ i, face i x = y i
  face_proj : ∀ k hp i x, (X k).face p hp i (next.proj k hp x) =
    s.proj k (Nat.lt_of_succ_lt hp) (face i x)
  face_incl : ∀ d hp i x, face i (next.incl d hp x) =
    s.incl d (Nat.lt_of_succ_lt hp) ((D d).face p hp i x)

/-- The points of the given hypercoverings whose faces are a given family of points have a smooth
cover, which contains the next levels of the given truncations. -/
theorem Level.exists_cover [Finite κ] [Finite δ] (hX : ∀ k, IsHypercovering (X k)) {p : ℕ}
    (s : Level X f p) : ∃ (S : SmoothProjectiveVariety)
      (q : ∀ (k : κ) (hp : p + 1 < m), S.points → ((X k).obj ⟨p + 1, hp⟩).points)
      (d : Fin (p + 2) → S.points → s.obj.points)
      (j : ∀ (d : δ) (hp : p + 1 < r d), ((D d).obj ⟨p + 1, hp⟩).points → S.points),
      (∀ k hp, IsRegularPairMap _ _ (q k hp)) ∧ (∀ i, IsRegularPairMap _ _ (d i)) ∧
      (∀ d hp, IsRegularPairMap _ _ (j d hp)) ∧ (∀ x, (fun i => d i x) ∈ s.matching) ∧
      (∀ y ∈ s.matching, ∃ x, ∀ i, d i x = y i) ∧
      (∀ k hp i x, (X k).face p hp i (q k hp x) = s.proj k (Nat.lt_of_succ_lt hp) (d i x)) ∧
      (∀ e hp i x, d i (j e hp x) = s.incl e (Nat.lt_of_succ_lt hp) ((D e).face p hp i x)) ∧
      ∀ k e hp x, q k (hp.trans_le (hr e)) (j e hp x) = (f k e).toFun (p + 1) hp x := by
  classical
  have := Fintype.ofFinite κ
  let Y : (κ × PLift (p + 1 < m)) ⊕ Fin (p + 2) → SmoothProjectiveVariety :=
    Sum.elim (fun k => (X k.1).obj ⟨p + 1, k.2.down⟩) fun _ => s.obj
  let R : Set (∀ i, (Y i).points) := {z | (fun j => z (Sum.inr j)) ∈ s.matching} ∩
    ⋂ (k : κ × PLift (p + 1 < m)) (j : Fin (p + 2)),
      {z | (X k.1).face p k.2.down j (z (Sum.inl k)) =
        s.proj k.1 (Nat.lt_of_succ_lt k.2.down) (z (Sum.inr j))}
  have hR : IsClosedLocus Y R :=
    (s.isClosedLocus Y Sum.inr (fun _ => id) fun _ => isRegularPairMap_inclusion subset_rfl).inter
      (isClosedLocus_iInter fun k => isClosedLocus_iInter fun j =>
        isClosedLocus_eq (X := Y) (Sum.inl k) (Sum.inr j) ((X k.1).isRegular_face p k.2.down j)
          (s.isRegular_proj k.1 _))
  let ρ : ∀ (h : {d // p + 1 < r d}) (i : (κ × PLift (p + 1 < m)) ⊕ Fin (p + 2)),
      ((D h.1).obj ⟨p + 1, h.2⟩).points → (Y i).points := fun h i => match i with
    | Sum.inl k => (f k.1 h.1).toFun (p + 1) h.2
    | Sum.inr j => fun x => s.incl h.1 (Nat.lt_of_succ_lt h.2) ((D h.1).face p h.2 j x)
  obtain ⟨S, π, incl, hπ, hincl, hπincl, hπR, hπsurj⟩ := hR.exists_cover_extend
    (fun h : {d // p + 1 < r d} => (D h.1).obj ⟨p + 1, h.2⟩) ρ
    (fun h i => match i with
      | Sum.inl k => (f k.1 h.1).isRegular _ _
      | Sum.inr j => isRegularPairMap_comp (s.isRegular_incl _ _) ((D h.1).isRegular_face p h.2 j))
    fun h y => ⟨s.incl_mem h.1 h.2 y, mem_iInter₂.2 fun k j =>
      ((f k.1 h.1).face_toFun p h.2 j y).trans (s.proj_incl k.1 _ _ _).symm⟩
  refine ⟨S, fun k hp => π (Sum.inl (k, ⟨hp⟩)), fun j => π (Sum.inr j), fun d hp => incl ⟨d, hp⟩,
    fun k hp => hπ (Sum.inl (k, ⟨hp⟩)), fun j => hπ (Sum.inr j), fun d hp => hincl ⟨d, hp⟩,
    fun x => (hπR x).1, fun y hy => ?_, fun k hp j x => mem_iInter₂.1 (hπR x).2 (k, ⟨hp⟩) j,
    fun d hp i x => hπincl ⟨d, hp⟩ (Sum.inr i) x,
    fun k d hp x => hπincl ⟨d, hp⟩ (Sum.inl (k, ⟨_⟩)) x⟩
  choose x hx using fun k : κ × PLift (p + 1 < m) =>
    (hX k.1).exists_face_eq p k.2.down _ (s.isMatching_proj k.1 _ y hy)
  obtain ⟨z, hz⟩ := hπsurj (fun i => match i with
    | Sum.inl k => x k
    | Sum.inr j => y j) ⟨hy, mem_iInter₂.2 fun k j => hx k j⟩
  exact ⟨z, fun i => hz (Sum.inr i)⟩

/-- There is a level over every level. -/
theorem Level.nonempty_next [Finite κ] [Finite δ] (hX : ∀ k, IsHypercovering (X k)) {p : ℕ}
    (s : Level X f p) : Nonempty s.Next := by
  obtain ⟨S, q, d, incl, hq, hd, hincl, hmatch, hsurj, hface, hdincl, hqincl⟩ :=
    s.exists_cover hX
  have hbase : ∀ i x, s.toBase (d i x) = s.toBase (d 0 x) := fun i x =>
    s.toBase_eq _ (hmatch x) i 0
  let t : Level X f (p + 1) :=
    { obj := S
      toBase := fun x => s.toBase (d 0 x)
      isRegular_toBase := isRegularPairMap_comp s.isRegular_toBase (hd 0)
      continuous_toBase := s.continuous_toBase.comp
        (FurtherTheory.continuous_of_isRegularPairMap (hd 0))
      matching := {y | ∀ i j : Fin (p + 2), i ≤ j → d i (y j.succ) = d j (y i.castSucc)}
      isClosedLocus := fun Y' e g hg => by
        convert isClosedLocus_iInter fun i : Fin (p + 2) => isClosedLocus_iInter
          fun j : Fin (p + 2) => isClosedLocus_iInter
            fun _ : i ≤ j => isClosedLocus_eq (e j.succ) (e i.castSucc)
              (isRegularPairMap_comp (hd i) (hg j.succ))
              (isRegularPairMap_comp (hd j) (hg i.castSucc)) using 1
        ext z
        simp only [mem_iInter]
        rfl
      toBase_eq := fun y hy => by
        suffices h : ∀ i, s.toBase (d 0 (y i)) = s.toBase (d 0 (y 0)) from
          fun i j => (h i).trans (h j).symm
        intro i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
        · rfl
        · exact (congrArg s.toBase (hy 0 i (Fin.zero_le _))).trans (hbase _ _)
      proj := q
      isRegular_proj := hq
      toBase_proj := fun k hp x => by
        rw [← (X k).toBase_face p hp 0, hface, s.toBase_proj]
      isMatching_proj := fun k hp y hy i j hij => by
        rw [hface, hface, hy i j hij]
      incl := incl
      isRegular_incl := hincl
      toBase_incl := fun e hp x => by
        rw [hdincl, s.toBase_incl, (D e).toBase_face]
      incl_mem := fun e hp x i j hij => by
        rw [hdincl, hdincl, (D e).face_face p hp i j hij]
      proj_incl := hqincl }
  exact ⟨t, d, hd, hbase, fun y => Iff.rfl, hmatch, hsurj, hface, hdincl⟩

/-- A level `0` that maps onto `Z` extends to a hypercovering between the given truncations and the
given hypercoverings. -/
theorem Level.exists_isHypercovering [Finite κ] [Finite δ] (hX : ∀ k, IsHypercovering (X k))
    (s₀ : Level X f 0) (hs₀ : Function.Surjective s₀.toBase)
    (hmatch : ∀ y, s₀.toBase (y 0) = s₀.toBase (y 1) → y ∈ s₀.matching) :
    ∃ E : SmoothTruncation Z m, IsHypercovering E ∧
      (∀ k, Nonempty (TruncationHom le_rfl E (X k))) ∧
        ∀ d, Nonempty (TruncationHom (hr d) (D d) E) := by
  let s : ∀ p, Level X f p := Nat.rec s₀ fun _ t =>
    (Classical.choice (t.nonempty_next hX)).next
  let n : ∀ p, (s p).Next := fun p => Classical.choice ((s p).nonempty_next hX)
  let E : SmoothTruncation Z m :=
    { obj := fun p => (s p).obj
      face := fun p _ => (n p).face
      isRegular_face := fun p _ => (n p).isRegular_face
      continuous_face := fun p _ i =>
        FurtherTheory.continuous_of_isRegularPairMap ((n p).isRegular_face i)
      face_face := fun p _ i j hij x => ((n p).mem_matching _).1 ((n (p + 1)).face_mem x) i j hij
      toBase := fun p => (s p).toBase
      isRegular_toBase := fun p => (s p).isRegular_toBase
      continuous_toBase := fun p => (s p).continuous_toBase
      toBase_face := fun p _ => (n p).toBase_face }
  refine ⟨E, ⟨fun _ => hs₀, fun p _ y hy => (n p).exists_face_eq y ?_⟩, fun k => ⟨?_⟩,
    fun d => ⟨?_⟩⟩
  · cases p with
    | zero => exact hmatch y hy
    | succ p => exact ((n p).mem_matching y).2 hy
  · exact
      { toFun := fun p => (s p).proj k
        isRegular := fun p => (s p).isRegular_proj k
        continuous := fun p hp =>
          FurtherTheory.continuous_of_isRegularPairMap ((s p).isRegular_proj k hp)
        face_toFun := fun p => (n p).face_proj k
        toBase_toFun := fun p => (s p).toBase_proj k }
  · exact
      { toFun := fun p => (s p).incl d
        isRegular := fun p => (s p).isRegular_incl d
        continuous := fun p hp =>
          FurtherTheory.continuous_of_isRegularPairMap ((s p).isRegular_incl d hp)
        face_toFun := fun p => (n p).face_incl d
        toBase_toFun := fun p => (s p).toBase_incl d }

variable (X f)

/-- A smooth cover of `Z` over the levels `0` of the given hypercoverings gives a level `0`. -/
theorem Level.exists_zero [Finite δ] (S : SmoothProjectiveVariety) (g : S.points → Z)
    (hg : IsRegularPairMap _ _ g) (hcg : Continuous g) (hsurj : Function.Surjective g)
    (q : ∀ k (hm : 0 < m), S.points → ((X k).obj ⟨0, hm⟩).points)
    (hq : ∀ k hm, IsRegularPairMap _ _ (q k hm))
    (hqg : ∀ k hm x, (X k).toBase ⟨0, hm⟩ (q k hm x) = g x) :
    ∃ s : Level X f 0, Function.Surjective s.toBase ∧
      ∀ y, s.toBase (y 0) = s.toBase (y 1) → y ∈ s.matching := by
  obtain ⟨S', i, j, hi, hj, hS', huniv⟩ :=
    exists_coproduct S fun h : {d // 0 < r d} => (D h.1).obj ⟨0, h.2⟩
  obtain ⟨G, hG, hcG, hGi, hGj⟩ := huniv g (fun h => (D h.1).toBase ⟨0, h.2⟩) hg
    (fun h => (D h.1).isRegular_toBase _) hcg fun h => (D h.1).continuous_toBase _
  choose Q hQ hcQ hQi hQj using fun k hm => huniv (q k hm) (fun h => (f k h.1).toFun 0 h.2)
    (hq k hm) (fun h => (f k h.1).isRegular 0 h.2)
    (FurtherTheory.continuous_of_isRegularPairMap (hq k hm)) fun h => (f k h.1).continuous 0 h.2
  have hQG : ∀ k hm x, (X k).toBase ⟨0, hm⟩ (Q k hm x) = G x := fun k hm x => by
    rcases hS' x with ⟨y, rfl⟩ | ⟨h, y, rfl⟩
    · rw [hQi, hGi, hqg]
    · rw [hQj, hGj, (f k h.1).toBase_toFun]
  exact ⟨{
    obj := S'
    toBase := G
    isRegular_toBase := hG
    continuous_toBase := hcG
    matching := {y | G (y 0) = G (y 1)}
    isClosedLocus := fun Y e q hq => isClosedLocus_eq (e 0) (e 1)
      (isRegularPairMap_comp hG (hq 0)) (isRegularPairMap_comp hG (hq 1))
    toBase_eq := fun y hy i j => by
      have hy : G (y 0) = G (y 1) := hy
      fin_cases i <;> fin_cases j <;> simp [hy]
    proj := Q
    isRegular_proj := hQ
    toBase_proj := hQG
    isMatching_proj := fun k hm y hy => (hQG k hm _).trans (Eq.trans hy (hQG k hm _).symm)
    incl := fun d hp => j ⟨d, hp⟩
    isRegular_incl := fun d hp => hj ⟨d, hp⟩
    toBase_incl := fun d hp => hGj ⟨d, hp⟩
    incl_mem := fun d h x => by
      rw [mem_ofPred_eq, hGj, hGj, (D d).toBase_face, (D d).toBase_face]
    proj_incl := fun k d h x => hQj k _ ⟨d, h⟩ x }, fun z =>
      (hsurj z).imp' i fun y hy => (hGi y).trans hy, fun y hy => hy⟩

end Level

/-- Finitely many truncated semi-simplicial smooth projective varieties over `Z` map to one
hypercovering with any larger number of levels. -/
theorem exists_isHypercovering_of_hom [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z)
    {δ : Type} [Finite δ] {r : δ → ℕ} (hr : ∀ d, r d ≤ m) (D : ∀ d, SmoothTruncation Z (r d)) :
    ∃ E : SmoothTruncation Z m, IsHypercovering E ∧
      ∀ d, Nonempty (TruncationHom (hr d) (D d) E) := by
  obtain ⟨S, g, hg, hcg, hsurj⟩ := exists_smoothCover hZ
  obtain ⟨s, hs, hmatch⟩ := Level.exists_zero (X := Empty.rec) (hr := hr) (D := D) Empty.rec S g hg
    hcg hsurj (fun k => k.elim) (fun k => k.elim) fun k => k.elim
  obtain ⟨E, hE, -, hDE⟩ := s.exists_isHypercovering (fun k => k.elim) hs hmatch
  exact ⟨E, hE, hDE⟩

/-- Finitely many hypercoverings have a common refinement. -/
theorem exists_isHypercovering_of_isHypercovering {κ : Type} [Finite κ] [Nonempty κ]
    {X : κ → SmoothTruncation Z m} (hX : ∀ k, IsHypercovering (X k)) :
    ∃ E : SmoothTruncation Z m, IsHypercovering E ∧
      ∀ k, Nonempty (TruncationHom le_rfl E (X k)) := by
  classical
  have := Fintype.ofFinite κ
  let k₀ := Classical.arbitrary κ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨X k₀, hX k₀, fun k => ⟨⟨fun p hp => absurd hp p.not_lt_zero,
      fun p hp => absurd hp p.not_lt_zero, fun p hp => absurd hp p.not_lt_zero,
      fun p hp => absurd hp (p + 1).not_lt_zero, fun p hp => absurd hp p.not_lt_zero⟩⟩⟩
  obtain ⟨S, π, hπ, hcπ, hrange⟩ := (isClosedLocus_iInter fun k => isClosedLocus_iInter fun l =>
    isClosedLocus_eq (X := fun k => (X k).obj ⟨0, hm⟩) k l ((X k).isRegular_toBase ⟨0, hm⟩)
      ((X l).isRegular_toBase ⟨0, hm⟩)).exists_cover
  have hbase : ∀ k l x, (X k).toBase ⟨0, hm⟩ (π k x) = (X l).toBase ⟨0, hm⟩ (π l x) := fun k l x =>
    mem_iInter₂.1 (hrange.subset (mem_range_self x)) k l
  obtain ⟨s, hs, hmatch⟩ := Level.exists_zero (δ := Empty) (r := Empty.rec) (hr := fun d => d.elim)
    (D := fun d => d.elim) X (fun _ d => d.elim) S (fun x => (X k₀).toBase ⟨0, hm⟩ (π k₀ x))
    (isRegularPairMap_comp ((X k₀).isRegular_toBase _) (hπ k₀))
    (((X k₀).continuous_toBase _).comp (hcπ k₀)) (fun z => by
      choose y hy using fun k => (hX k).surjective_toBase hm z
      obtain ⟨x, hx⟩ := hrange.superset (mem_iInter₂.2 fun k l => (hy k).trans (hy l).symm)
      exact ⟨x, (congrArg (fun y => (X k₀).toBase ⟨0, hm⟩ (y k₀)) hx).trans (hy k₀)⟩)
    (fun k _ => π k) (fun k _ => hπ k) fun k _ => hbase k k₀
  obtain ⟨E, hE, hEX, -⟩ := s.exists_isHypercovering hX hs hmatch
  exact ⟨E, hE, hEX⟩

/-- A truncated semi-simplicial smooth projective variety over `Z` maps to a hypercovering. -/
theorem exists_isHypercovering_hom [FiniteDimensional ℂ V] (hZ : IsZariskiClosedPair Z) {r : ℕ}
    (h : r ≤ m) (D : SmoothTruncation Z r) :
    ∃ X : SmoothTruncation Z m, IsHypercovering X ∧ Nonempty (TruncationHom h D X) := by
  obtain ⟨X, hX, hDX⟩ := exists_isHypercovering_of_hom hZ (fun _ : Unit => h) fun _ => D
  exact ⟨X, hX, hDX ()⟩

/-- Two hypercoverings have a common refinement. -/
theorem exists_isHypercovering_common {X X' : SmoothTruncation Z m} (hX : IsHypercovering X)
    (hX' : IsHypercovering X') :
    ∃ Y : SmoothTruncation Z m, IsHypercovering Y ∧ Nonempty (TruncationHom le_rfl Y X) ∧
      Nonempty (TruncationHom le_rfl Y X') := by
  obtain ⟨Y, hY, h⟩ := exists_isHypercovering_of_isHypercovering (X := fun b => cond b X X')
    fun b => b.rec hX' hX
  exact ⟨Y, hY, h true, h false⟩

end FurtherNotions.WeightFiltration
