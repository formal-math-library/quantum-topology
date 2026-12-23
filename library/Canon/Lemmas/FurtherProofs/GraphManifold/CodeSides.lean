/-
The groups of the trees at a node of a closed tree.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSplit
import Canon.Lemmas.FurtherProofs.GraphManifold.ConeSlope
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The trees at a node

At a node of a closed tree of pieces there are three trees.  Each of them is seen here with its
group and the map to the group of the whole, together with what lies outside.

## Main definitions

* `GraphManifold.IsOutside`: the group of a closed tree as the amalgam of the group of one of its
  subtrees and that of the rest.
* `GraphManifold.IsClosedNode`: the group of a node with three trees, with their groups.
* `GraphManifold.IsBranch`: a subtree of a tree.

## Main results

* `GraphManifold.IsClosedNode.isOutside`: what lies outside of a tree at a node.
* `GraphManifold.IsOutside.exists_node`: a tree with a node, with what lies outside of it.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {G T : Type u} [Group G] [Group T]

/-- The group `G` is the amalgam of the group `T` of a tree and that of the tree `R`, glued to it by
`C`. -/
def IsOutside (R : Code) (C : Gluing) (g : Lattice →* T) (l : T →* G) : Prop :=
  ∃ (S : Type u) (_ : Group S) (f : Lattice →* S) (k : S →* G),
    R.IsGroup S f ∧ IsAmalgam (f.comp C.hom) g k l

/-- The group `G`, with the map `p`, is that of a node with the trees `c i`, whose groups are `S i`
with the maps `f i` of the tori and `k i` to `G`. -/
structure IsClosedNode (A : Fin 3 → Gluing) (c : Fin 3 → Code) {S : Fin 3 → Type u}
    [∀ i, Group (S i)] (f : ∀ i, Lattice →* S i) (k : ∀ i, S i →* G) (p : PantsGroup →* G) :
    Prop where
  isGroup : ∀ i, (c i).IsGroup (S i) (f i)
  isPartialNode : IsPartialNode A f Set.univ p k

section Node

variable {A : Fin 3 → Gluing} {c : Fin 3 → Code} {S : Fin 3 → Type u} [∀ i, Group (S i)]
  {f : ∀ i, Lattice →* S i} {k : ∀ i, S i →* G} {p : PantsGroup →* G}

/-- The group of a node with three trees. -/
theorem IsClosedNode.isNodeGroup (h : IsClosedNode A c f k p) :
    IsNodeGroup A (fun i => some (c i)) G p :=
  ⟨S, _, f, k, nofun, fun i _ hs => Option.some_injective _ hs ▸ h.isGroup i,
    fun i _ => h.isPartialNode.comp_eq i trivial, fun H _ p' k' hk' =>
      h.isPartialNode.existsUnique H p' k' (fun i _ => hk' i nofun) fun _ hi => absurd trivial hi⟩

/-- A node with three trees, with their groups. -/
theorem IsNodeGroup.exists_isClosedNode (h : IsNodeGroup A (fun i => some (c i)) G p) :
    ∃ (S : Fin 3 → Type u) (_ : ∀ i, Group (S i)) (f : ∀ i, Lattice →* S i) (k : ∀ i, S i →* G),
      IsClosedNode A c f k p := by
  obtain ⟨S, _, f, k, -, hc, hk, hu⟩ := h
  exact ⟨S, _, f, k, fun i => hc i _ rfl, fun i _ => hk i nofun, fun i hi => absurd trivial hi,
    fun H _ p' k' hk' _ => hu H p' k' fun i _ => hk' i trivial⟩

/-- The boundary circles of the pair of pants can be rotated to any place. -/
theorem exists_rotation_add (i : Fin 3) : ∃ σ : PantsGroup ≃* PantsGroup,
    ∀ j, σ.toMonoidHom.comp (peripheral j) = peripheral (i + j) := by
  obtain ⟨σ, hσ⟩ := exists_rotation
  fin_cases i
  · exact ⟨.refl _, fun j => by rw [Fin.zero_eta, zero_add]; rfl⟩
  · exact ⟨σ, fun j => (hσ j).trans (congrArg peripheral (add_comm j 1))⟩
  · refine ⟨σ.trans σ, fun j => ?_⟩
    have h : (2 : Fin 3) + j = j + 1 + 1 := by fin_cases j <;> rfl
    exact (congrArg σ.toMonoidHom.comp (hσ j)).trans ((hσ _).trans (congrArg peripheral h.symm))

/-- What lies outside of a tree at a node. -/
theorem IsClosedNode.isOutside (h : IsClosedNode A c f k p) (i : Fin 3) :
    IsOutside (.node (A (i + 1)) (c (i + 1)) (A (i + 2)) (c (i + 2))) (A i) (f i) (k i) := by
  obtain ⟨h12, h1i, h2i, hj⟩ :
      i + 1 ≠ i + 2 ∧ i + 1 ≠ i ∧ i + 2 ≠ i ∧ ∀ j ≠ i, j = i + 1 ∨ j = i + 2 := by
    decide +revert
  have hi : (Set.univ : Set (Fin 3)) = insert i {i}ᶜ := by
    ext j
    simp [em]
  obtain ⟨W, _, p₀, k₀, h₀⟩ := exists_isPartialNode A f {i}ᶜ
  obtain ⟨κ, -, h3⟩ := (hi ▸ h.isPartialNode).exists_isAmalgam (by simp) h₀
  obtain ⟨σ, hσ⟩ := exists_rotation_add i
  have hp (j) : (p₀.comp σ.toMonoidHom).comp (peripheral j) = p₀.comp (peripheral (i + j)) :=
    congrArg p₀.comp (hσ j)
  refine ⟨W, _, p₀.comp (peripheral i), κ, ⟨S (i + 1), S (i + 2), _, _, f (i + 1), f (i + 2),
    p₀.comp σ.toMonoidHom, k₀ (i + 1), k₀ (i + 2), h.isGroup _, h.isGroup _, ?_, ?_, ?_,
    fun H _ p' k' l' hk' hl' => ?_⟩, h3⟩
  · rw [hp]
    exact h₀.comp_eq _ h1i
  · rw [hp]
    exact h₀.comp_eq _ h2i
  · rw [hp, add_zero]
  · let K : ∀ j, S j →* H := update (update (fun _ => 1) (i + 1) k') (i + 2) l'
    have hK1 : K (i + 1) = k' := (update_of_ne h12 ..).trans (update_self ..)
    have hK2 : K (i + 2) = l' := update_self ..
    have hKi : K i = 1 := (update_of_ne h2i.symm ..).trans (update_of_ne h1i.symm ..)
    have hp' (j) : (p'.comp σ.symm.toMonoidHom).comp (peripheral (i + j)) =
        p'.comp (peripheral j) := by
      rw [← hσ]
      exact MonoidHom.ext fun v => congrArg p' (σ.symm_apply_apply _)
    obtain ⟨a, ⟨h4, h5⟩, h6⟩ := h₀.existsUnique H (p'.comp σ.symm.toMonoidHom) K (fun j hj' => by
      rcases hj j hj' with rfl | rfl
      · rw [hK1, hp', hk']
      · rw [hK2, hp', hl']) fun j hj' => by
        obtain rfl : j = i := not_not.1 hj'
        exact hKi
    refine ⟨a, ⟨?_, (h5 _).trans hK1, (h5 _).trans hK2⟩, fun b hb => h6 b ⟨?_, fun j => ?_⟩⟩
    · rw [← MonoidHom.comp_assoc, h4]
      exact MonoidHom.ext fun x => congrArg p' (σ.symm_apply_apply x)
    · rw [← hb.1]
      exact MonoidHom.ext fun x => congrArg (b.comp p₀) (σ.apply_symm_apply x).symm
    · rcases eq_or_ne j i with rfl | hji
      · rw [h₀.eq_one j (by simp), MonoidHom.comp_one, hKi]
      · rcases hj j hji with rfl | rfl
        exacts [hb.2.1.trans hK1.symm, hb.2.2.trans hK2.symm]

end Node

/-- The group of the pair of pants times the circle is the amalgam of those of two boundary tori
along the fibre. -/
theorem exists_hom_pantsGroup {Q : Type*} [Group Q] {a b : Lattice →* Q}
    (h : a (.ofAdd ![0, 1]) = b (.ofAdd ![0, 1])) :
    ∃ p : PantsGroup →* Q, p.comp (peripheral 1) = a ∧ p.comp (peripheral 2) = b := by
  let q : FreeGroup (Fin 2) →* Q := FreeGroup.lift ![a (.ofAdd ![1, 0]), b (.ofAdd ![1, 0])]
  have hq (x) : Commute (q x) (a (.ofAdd ![0, 1])) := by
    have h1 : Subgroup.closure (Set.range (FreeGroup.of (α := Fin 2))) ≤
        (Subgroup.centralizer {a (.ofAdd ![0, 1])}).comap q := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      refine Subgroup.mem_centralizer_singleton_iff.2 ?_
      fin_cases i
      · simpa [q] using ((Commute.all (.ofAdd ![1, 0] : Lattice) (.ofAdd ![0, 1])).map a).eq
      · simpa [q, h] using ((Commute.all (.ofAdd ![1, 0] : Lattice) (.ofAdd ![0, 1])).map b).eq
    exact Subgroup.mem_centralizer_singleton_iff.1 (h1 (by simp [FreeGroup.closure_range_of]))
  refine ⟨q.noncommCoprod (zpowersHom Q (a (.ofAdd ![0, 1]))) fun x n => (hq x).zpow_right _,
    MonoidHom.ext fun v => ?_, MonoidHom.ext fun v => ?_⟩
  · change q (boundaryWord 1 ^ v.toAdd 0) * a (.ofAdd ![0, 1]) ^ v.toAdd 1 = a v
    rw [map_zpow, map_eq_zpow_mul_zpow a v]
    simp [boundaryWord, q]
  · change q (boundaryWord 2 ^ v.toAdd 0) * a (.ofAdd ![0, 1]) ^ v.toAdd 1 = b v
    rw [map_zpow, map_eq_zpow_mul_zpow b v, h]
    simp [boundaryWord, q]

/-- The group of the pair of pants times the circle is generated by the fibre and two boundary
curves, up to powers of the fibre. -/
theorem eq_top_of_mem {S : Subgroup PantsGroup} (h0 : (1, .ofAdd 1) ∈ S)
    (h1 : ∀ i ≠ 0, ∃ k : ℤ, peripheral i (.ofAdd ![1, k]) ∈ S) : S = ⊤ := by
  have h2 (i) (hi : i ≠ 0) : (boundaryWord i, 1) ∈ S := by
    obtain ⟨k, hk⟩ := h1 i hi
    simpa [peripheral, ← ofAdd_zsmul, ← ofAdd_add] using mul_mem hk (zpow_mem h0 (-k))
  have h3 : S.comap (MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative ℤ)) = ⊤ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [h2 1 (by decide), h2 2 (by decide)]
  refine eq_top_iff.2 fun x _ => ?_
  have h4 : x.1 ∈ S.comap (MonoidHom.inl (FreeGroup (Fin 2)) (Multiplicative ℤ)) :=
    h3 ▸ Subgroup.mem_top _
  have h5 := mul_mem (Subgroup.mem_comap.1 h4) (zpow_mem h0 x.2.toAdd)
  simpa [← ofAdd_zsmul] using h5

/-- The tree at the torus `i` of a node, with its group `S`, the map `f` of the boundary torus and
the map `k` to the group `T` of a tree, where `p` is the map of the group of the node. -/
structure IsBranch (A : Gluing) (r : Code) (i : Fin 3) {S : Type u} [Group S] (f : Lattice →* S)
    (k : S →* T) (p : PantsGroup →* T) : Prop where
  isGroup : r.IsGroup S f
  comp_eq : k.comp f = (p.comp (peripheral i)).comp A.hom

variable {R r s : Code} {A B C : Gluing} {g : Lattice →* T} {l : T →* G}

/-- A tree with a node, with what lies outside of it.  Its group is the amalgam of those of the two
subtrees along the fibre. -/
theorem IsOutside.exists_node (h : IsOutside R C g l) (hT : (Code.node A r B s).IsGroup T g) :
    ∃ (S₁ S₂ : Type u) (_ : Group S₁) (_ : Group S₂) (f₁ : Lattice →* S₁) (f₂ : Lattice →* S₂)
      (k₁ : S₁ →* T) (k₂ : S₂ →* T) (p : PantsGroup →* T),
      g = p.comp (peripheral 0) ∧ IsBranch A r 1 f₁ k₁ p ∧ IsBranch B s 2 f₂ k₂ p ∧
        IsOutside (.node B s C.symm R) A f₁ (l.comp k₁) ∧
        IsOutside (.node C.symm R A r) B f₂ (l.comp k₂) ∧
        IsNodeGroup ![C.symm, A, B] (fun i => some ((![R, r, s] : Fin 3 → Code) i)) G (l.comp p) ∧
        (∀ (Q : Type u) [Group Q] (a : S₁ →* Q) (b : S₂ →* Q),
          a (f₁ (A.symm.hom (.ofAdd ![0, 1]))) = b (f₂ (B.symm.hom (.ofAdd ![0, 1]))) →
            ∃ u : T →* Q, u.comp k₁ = a ∧ u.comp k₂ = b) ∧
        ∀ K : Subgroup T, k₁.range ≤ K → k₂.range ≤ K → K = ⊤ := by
  obtain ⟨S₀, _, f₀, k₀, hR, hG⟩ := h
  obtain ⟨S₁, S₂, _, _, f₁, f₂, p, k₁, k₂, hr, hs, hk₁, hk₂, rfl, hu⟩ := hT
  let S : Fin 3 → Type u := fun | 0 => S₀ | 1 => S₁ | 2 => S₂
  let _ : ∀ i, Group (S i) := fun | 0 => ‹Group S₀› | 1 => ‹Group S₁› | 2 => ‹Group S₂›
  let f : ∀ i, Lattice →* S i := fun | 0 => f₀ | 1 => f₁ | 2 => f₂
  let k : ∀ i, S i →* G := fun | 0 => k₀ | 1 => l.comp k₁ | 2 => l.comp k₂
  have key : IsClosedNode ![C.symm, A, B] ![R, r, s] f k (l.comp p) := by
    refine ⟨fun | 0 => hR | 1 => hr | 2 => hs, fun
      | 0 => fun _ => hG.symm.comp_eq
      | 1 => fun _ => congrArg l.comp hk₁
      | 2 => fun _ => congrArg l.comp hk₂, fun i hi => absurd trivial hi,
      fun H _ p' k' hk' _ => ?_⟩
    obtain ⟨a, ⟨h1, h2, h3⟩, h4⟩ := hu H p' (k' 1) (k' 2) (hk' 1 trivial) (hk' 2 trivial)
    obtain ⟨b, ⟨h5, h6⟩, h7⟩ :=
      hG.symm.existsUnique H a (k' 0) ((hk' 0 trivial).trans (by rw [← h1]; rfl))
    refine ⟨b, ⟨by rw [← MonoidHom.comp_assoc, h5, h1], fun
      | 0 => h6
      | 1 => by rw [← h2, ← h5]; rfl
      | 2 => by rw [← h3, ← h5]; rfl⟩, fun c hc => h7 c ⟨?_, hc.2 0⟩⟩
    exact h4 _ ⟨hc.1, hc.2 1, hc.2 2⟩
  have hA (A : Gluing) (v) : A.symm.hom (A.hom v) = v := A.hom_injective (A.hom_symm_hom _)
  refine ⟨S₁, S₂, _, _, f₁, f₂, k₁, k₂, p, rfl, ⟨hr, hk₁⟩, ⟨hs, hk₂⟩, key.isOutside 1,
    key.isOutside 2, key.isNodeGroup, fun Q _ a b hab => ?_, fun K h1 h2 => ?_⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_hom_pantsGroup (a := (a.comp f₁).comp A.symm.hom)
      (b := (b.comp f₂).comp B.symm.hom) hab
    refine (hu Q q a b ?_ ?_).exists.imp fun _ h => h.2
    · rw [hq1]
      exact MonoidHom.ext fun v => congrArg (a.comp f₁) (hA A v).symm
    · rw [hq2]
      exact MonoidHom.ext fun v => congrArg (b.comp f₂) (hA B v).symm
  · have hp1 (v) : p (peripheral 1 v) ∈ K := by
      have h3 := DFunLike.congr_fun hk₁ (A.symm.hom v)
      simp only [MonoidHom.comp_apply, A.hom_symm_hom] at h3
      exact h3 ▸ h1 ⟨_, rfl⟩
    have hp2 (v) : p (peripheral 2 v) ∈ K := by
      have h3 := DFunLike.congr_fun hk₂ (B.symm.hom v)
      simp only [MonoidHom.comp_apply, B.hom_symm_hom] at h3
      exact h3 ▸ h2 ⟨_, rfl⟩
    have hp : K.comap p = ⊤ := eq_top_of_mem (by simpa [peripheral] using hp1 (.ofAdd ![0, 1]))
      fun i hi => ⟨0, match i, hi with | 1, _ => hp1 _ | 2, _ => hp2 _⟩
    obtain ⟨a, ⟨h3, h4, h5⟩, -⟩ := hu K (p.codRestrict K fun x =>
      show x ∈ K.comap p from hp ▸ Subgroup.mem_top x)
      (k₁.codRestrict K fun x => h1 ⟨x, rfl⟩) (k₂.codRestrict K fun x => h2 ⟨x, rfl⟩)
      (MonoidHom.ext fun v => Subtype.ext (DFunLike.congr_fun hk₁ v))
      (MonoidHom.ext fun v => Subtype.ext (DFunLike.congr_fun hk₂ v))
    have h6 : K.subtype.comp a = .id T := (hu T p k₁ k₂ hk₁ hk₂).unique
      ⟨by rw [MonoidHom.comp_assoc, h3]; rfl, by rw [MonoidHom.comp_assoc, h4]; rfl,
        by rw [MonoidHom.comp_assoc, h5]; rfl⟩ ⟨rfl, rfl, rfl⟩
    exact eq_top_iff.2 fun x _ =>
      (show ((a x : K) : T) = x from DFunLike.congr_fun h6 x) ▸ (a x).2

end FurtherProofs.GraphManifold
