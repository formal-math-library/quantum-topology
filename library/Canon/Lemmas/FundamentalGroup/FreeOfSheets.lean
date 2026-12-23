/-
The fundamental group of a space that is cut into a simply connected piece by disjoint sheets.
-/
import Canon.Lemmas.FundamentalGroup.OpenCover
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Spaces cut open along disjoint sheets

Let a space be the union of an open simply connected set `Y₀` and of pairwise disjoint open
simply connected sets `O i`, each of which meets `Y₀` in two disjoint open path-connected sets
`Sm i` and `Sp i` (the two sides of a sheet `O i \ Y₀`).  Then the fundamental group of the space
is free on the index set: the generator `i` is the class of a loop that leaves the base point
inside `Y₀`, crosses `O i` from `Sm i` to `Sp i`, and returns inside `Y₀`.

The homomorphism to the free group is the extension, by the cocycle form of the Seifert-van
Kampen theorem, of the function that counts the crossings of a path inside one `O i`.

## Main results

* `FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets_univ`: the statement for a cover of a
  whole space.
* `FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets`: the statement for open subsets of an
  ambient space and the subspace that they cover.
* `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets_univ`,
  `FundamentalGroup.exists_mulEquiv_cocycle_of_sheets`: the same isomorphisms together with the
  crossing function on all paths, which computes the image of every loop that is cut into pieces
  inside `Y₀` or inside one set `O i`.
-/

open Set unitInterval Topology MulOpposite

namespace FundamentalGroup

open VanKampen

section Univ

variable {T : Type*} [TopologicalSpace T] {ι : Type*} {Y₀ : Set T} {O Sm Sp : ι → Set T}

/-- A path in a union of pairwise disjoint open sets stays in one of them. -/
theorem exists_forall_mem_of_disjoint (hO : ∀ i, IsOpen (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {a b : T} (p : Path a b)
    (hp : ∀ t, p t ∈ ⋃ i, O i) : ∃ i, ∀ t, p t ∈ O i := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hp 0)
  refine ⟨i, ?_⟩
  have hclopen : IsClopen {t : I | p t ∈ O i} := by
    refine ⟨?_, (hO i).preimage p.continuous⟩
    have : {t : I | p t ∈ O i}ᶜ = p ⁻¹' ⋃ j ∈ {j | j ≠ i}, O j := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, mem_iUnion, exists_prop]
      constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hp t)
        exact ⟨j, fun hji => h (hji ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ h
        exact (hdisj j i hji).le_bot ⟨hj, h⟩
    rw [← isOpen_compl_iff, this]
    exact (isOpen_biUnion fun j _ => hO j).preimage p.continuous
  have huniv := hclopen.eq_univ ⟨0, hi⟩
  intro t
  have ht : t ∈ {t : I | p t ∈ O i} := by rw [huniv]; trivial
  exact ht

/-- A path in the union of two disjoint open sets that starts in the second one stays in it. -/
theorem forall_mem_of_disjoint_union {A B : Set T} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) {a b : T} (p : Path a b) (hp : ∀ t, p t ∈ A ∪ B) (h0 : p 0 ∈ B) :
    ∀ t, p t ∈ B := by
  have hclopen : IsClopen {t : I | p t ∈ B} := by
    refine ⟨?_, hB.preimage p.continuous⟩
    have : {t : I | p t ∈ B}ᶜ = p ⁻¹' A := by
      ext t
      simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage]
      constructor
      · intro h
        exact (hp t).resolve_right h
      · intro h h'
        exact hAB.le_bot ⟨h, h'⟩
    rw [← isOpen_compl_iff, this]
    exact hA.preimage p.continuous
  have huniv := hclopen.eq_univ ⟨0, h0⟩
  intro t
  have ht : t ∈ {t : I | p t ∈ B} := by rw [huniv]; trivial
  exact ht

open Classical in
/-- The value of a point with respect to a family of sets `Sp i`: the generator `i` of the free
group if the point lies in `Sp i`, and `1` if it lies in none of these sets. -/
noncomputable def sideValue (Sp : ι → Set T) (x : T) : FreeGroup ι :=
  if h : ∃ i, x ∈ Sp i then FreeGroup.of h.choose else 1

omit [TopologicalSpace T] in
/-- The value of a point of `Sp i` is the generator `i`, when the sets `Sp i` are pairwise
disjoint. -/
theorem sideValue_of_mem (hSp : ∀ i j (x : T), x ∈ Sp i → x ∈ Sp j → i = j) {i : ι} {x : T}
    (hx : x ∈ Sp i) : sideValue Sp x = FreeGroup.of i := by
  have h : ∃ i, x ∈ Sp i := ⟨i, hx⟩
  rw [sideValue, dif_pos h, hSp _ _ x h.choose_spec hx]

omit [TopologicalSpace T] in
/-- The value of a point that lies in no set `Sp i` is `1`. -/
theorem sideValue_of_forall_notMem {x : T} (hx : ∀ i, x ∉ Sp i) : sideValue Sp x = 1 := by
  rw [sideValue, dif_neg]
  rintro ⟨i, hi⟩
  exact hx i hi

open Classical in
/-- The crossing function of the sheets: a path that stays inside one of the sets `O i` is sent
to the quotient of the values of its end point and of its starting point, and every other path
to `1`.  The values are taken in the opposite group, because the product of the fundamental
group composes loops from right to left. -/
noncomputable def sheetCocycle (O Sp : ι → Set T) (a b : T) (p : Path a b) : (FreeGroup ι)ᵐᵒᵖ :=
  if ∃ i, ∀ t, p t ∈ O i then op (sideValue Sp b * (sideValue Sp a)⁻¹) else 1

/-- Two functions on the paths of a space that are multiplicative and invariant under homotopy
agree on all paths inside a simply connected set `s` as soon as they agree on one path inside
`s` from a fixed point to each point of `s`. -/
theorem eq_of_forall_eq_of_isSimplyConnected {H : Type*} [Group H]
    {Θ₁ Θ₂ : ∀ a b : T, Path a b → H}
    (h₁ : ∀ {a b c : T} (p : Path a b) (q : Path b c), Θ₁ _ _ (p.trans q) = Θ₁ _ _ p * Θ₁ _ _ q)
    (h₁' : ∀ {a b : T} (p q : Path a b), p.Homotopic q → Θ₁ _ _ p = Θ₁ _ _ q)
    (h₂ : ∀ {a b c : T} (p : Path a b) (q : Path b c), Θ₂ _ _ (p.trans q) = Θ₂ _ _ p * Θ₂ _ _ q)
    (h₂' : ∀ {a b : T} (p q : Path a b), p.Homotopic q → Θ₂ _ _ p = Θ₂ _ _ q)
    {s : Set T} (hs : IsSimplyConnected s) {c : T} (ω : ∀ x, x ∈ s → Path c x)
    (hω : ∀ x hx t, ω x hx t ∈ s) (heq : ∀ x hx, Θ₁ _ _ (ω x hx) = Θ₂ _ _ (ω x hx))
    {a b : T} (p : Path a b) (hp : ∀ t, p t ∈ s) : Θ₁ _ _ p = Θ₂ _ _ p := by
  have ha : a ∈ s := by simpa using hp 0
  have hb : b ∈ s := by simpa using hp 1
  have hom : ((ω a ha).trans p).Homotopic (ω b hb) :=
    Path.Homotopic.of_forall_mem_of_isSimplyConnected hs _ _ (Path.trans_mem (hω a ha) hp)
      (hω b hb)
  have e1 := h₁' _ _ hom
  have e2 := h₂' _ _ hom
  rw [h₁, heq a ha, heq b hb] at e1
  rw [h₂] at e2
  exact mul_left_cancel (e1.trans e2.symm)

/-- The crossing function is trivial on the paths inside `Y₀`: such a path inside a set `O i`
stays on one side of the sheet. -/
theorem sheetCocycle_eq_one (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hSm : ∀ i, IsOpen (Sm i)) (hSp : ∀ i, IsOpen (Sp i))
    (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i) (hSdisj : ∀ i, Disjoint (Sm i) (Sp i))
    {a b : T} (p : Path a b) (hp : ∀ t, p t ∈ Y₀) : sheetCocycle O Sp a b p = 1 := by
  have hSpO : ∀ i, Sp i ⊆ O i := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).1
  have hSmO : ∀ i, Sm i ⊆ O i := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inl hx).1
  have huniq : ∀ {i j : ι} {x : T}, x ∈ O i → x ∈ O j → i = j := fun {i j x} hi hj => by
    by_contra h
    exact (hdisj i j h).le_bot ⟨hi, hj⟩
  unfold sheetCocycle
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have hp' : ∀ t, p t ∈ Sm i ∪ Sp i := fun t => by rw [← hside]; exact ⟨hi t, hp t⟩
    by_cases h0 : p 0 ∈ Sp i
    · have hall := forall_mem_of_disjoint_union (hSm i) (hSp i) (hSdisj i) p hp' h0
      have ha : a ∈ Sp i := by simpa using hall 0
      have hb : b ∈ Sp i := by simpa using hall 1
      have hinj : ∀ i j (x : T), x ∈ Sp i → x ∈ Sp j → i = j := fun i j x hi hj =>
        huniq (hSpO i hi) (hSpO j hj)
      rw [sideValue_of_mem hinj ha, sideValue_of_mem hinj hb, mul_inv_cancel, op_one]
    · have h0' : p 0 ∈ Sm i := (hp' 0).resolve_right h0
      have hall := forall_mem_of_disjoint_union (hSp i) (hSm i) (hSdisj i).symm p
        (fun t => (hp' t).symm) h0'
      have ha : a ∈ Sm i := by simpa using hall 0
      have hb : b ∈ Sm i := by simpa using hall 1
      have hnot : ∀ {x : T}, x ∈ Sm i → ∀ j, x ∉ Sp j := fun {x} hx j hj => by
        have hij : i = j := huniq (hSmO i hx) (hSpO j hj)
        subst hij
        exact (hSdisj i).le_bot ⟨hx, hj⟩
      rw [sideValue_of_forall_notMem (hnot ha), sideValue_of_forall_notMem (hnot hb),
        mul_inv_cancel, op_one]
  · rfl

/-- A path composed with the inverse of a composite that ends with it, conjugated by the first
factor of the composite, is homotopic to a constant path. -/
theorem homotopic_refl_of_trans {a b c : T} (A : Path a b) (W : Path b c) :
    (A.trans (W.trans (A.trans W).symm)).Homotopic (Path.refl a) :=
  ⟨((Path.Homotopy.transAssoc A W (A.trans W).symm).symm).trans
    (Path.Homotopy.reflTransSymm (A.trans W)).symm⟩

/-- **A space cut open along disjoint sheets has a free fundamental group, with its crossing
function.**  Let the space `T` be the union of an open simply connected set `Y₀` and of pairwise
disjoint open simply connected sets `O i`, each of which meets `Y₀` in two disjoint open
path-connected sets `Sm i` and `Sp i`.  Then there are an isomorphism `ψ` from the fundamental
group of `T` at a point of `Y₀` to the free group on the index set and a function `Ψ` on all
paths of `T`, with values in the opposite group, such that `Ψ` is multiplicative on composable
paths and invariant under homotopy, is `1` on the paths inside `Y₀`, is the quotient of the
values of the end point and of the starting point on the paths inside one `O i`, and computes
`ψ` on loops.  In particular `ψ` sends to the generator `i` the class of every loop that runs
inside `Y₀` to a point of `Sm i`, then inside `O i` to a point of `Sp i`, and back inside
`Y₀`. -/
theorem exists_mulEquiv_cocycle_of_sheets_univ (hY₀ : IsOpen Y₀) (hO : ∀ i, IsOpen (O i))
    (hcov : Y₀ ∪ ⋃ i, O i = univ)
    (hY₀sc : IsSimplyConnected Y₀) (hOsc : ∀ i, IsSimplyConnected (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hSm : ∀ i, IsOpen (Sm i)) (hSp : ∀ i, IsOpen (Sp i))
    (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i) (hSdisj : ∀ i, Disjoint (Sm i) (Sp i))
    (hSmc : ∀ i, IsPathConnected (Sm i)) (hSpc : ∀ i, IsPathConnected (Sp i))
    {y₀ : T} (hy₀ : y₀ ∈ Y₀) :
    ∃ (ψ : FundamentalGroup T y₀ ≃* FreeGroup ι) (Ψ : ∀ a b : T, Path a b → (FreeGroup ι)ᵐᵒᵖ),
      (∀ {a b c : T} (p : Path a b) (q : Path b c), Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {a b : T} (p q : Path a b), p.Homotopic q → Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {a b : T} (p : Path a b), (∀ t, p t ∈ Y₀) → Ψ _ _ p = 1) ∧
      (∀ (i : ι) {a b : T} (p : Path a b), (∀ t, p t ∈ O i) →
        Ψ _ _ p = op (sideValue Sp b * (sideValue Sp a)⁻¹)) ∧
      (∀ l : Path y₀ y₀,
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop) ∧
      ∀ (i : ι) {a b : T} (ζm : Path y₀ a) (κ : Path a b) (ζp : Path y₀ b),
        (∀ t, ζm t ∈ Y₀) → (∀ t, κ t ∈ O i) → (∀ t, ζp t ∈ Y₀) → a ∈ Sm i → b ∈ Sp i →
        ψ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((ζm.trans κ).trans ζp.symm))) = FreeGroup.of i := by
  classical
  have hVo : IsOpen (⋃ i, O i) := isOpen_iUnion hO
  have hSpO : ∀ i, Sp i ⊆ O i := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).1
  have hSmO : ∀ i, Sm i ⊆ O i := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inl hx).1
  have hSpY : ∀ i, Sp i ⊆ Y₀ := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).2
  have hSmY : ∀ i, Sm i ⊆ Y₀ := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inl hx).2
  have huniq : ∀ {i j : ι} {x : T}, x ∈ O i → x ∈ O j → i = j := fun {i j x} hi hj => by
    by_contra h
    exact (hdisj i j h).le_bot ⟨hi, hj⟩
  have hSpval : ∀ {i : ι} {x : T}, x ∈ Sp i → sideValue Sp x = FreeGroup.of i := fun {i x} hx =>
    sideValue_of_mem (fun i j x hi hj => huniq (hSpO i hi) (hSpO j hj)) hx
  have hSmval : ∀ {i : ι} {x : T}, x ∈ Sm i → sideValue Sp x = 1 := fun {i x} hx =>
    sideValue_of_forall_notMem fun j hj => by
      have hij : i = j := huniq (hSmO i hx) (hSpO j hj)
      subst hij
      exact (hSdisj i).le_bot ⟨hx, hj⟩
  have hYval : ∀ {x : T}, x ∉ Y₀ → sideValue Sp x = 1 := fun {x} hx =>
    sideValue_of_forall_notMem fun i hi => hx (hSpY i hi)
  -- the values of the crossing function
  have hΦY : ∀ {a b : T} (p : Path a b), (∀ t, p t ∈ Y₀) → sheetCocycle O Sp a b p = 1 :=
    fun p hp => sheetCocycle_eq_one hdisj hSm hSp hside hSdisj p hp
  have hΦO : ∀ {a b : T} (p : Path a b) (i : ι), (∀ t, p t ∈ O i) →
      sheetCocycle O Sp a b p = op (sideValue Sp b * (sideValue Sp a)⁻¹) :=
    fun p i hp => if_pos ⟨i, hp⟩
  have hcY : IsCocycleOn Y₀ (sheetCocycle O Sp) := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq _ => ?_⟩
    · rw [hΦY _ (Path.trans_mem hp hq), hΦY p hp, hΦY q hq, one_mul]
    · rw [hΦY p hp, hΦY q hq]
  have hcV : IsCocycleOn (⋃ i, O i) (sheetCocycle O Sp) := by
    refine ⟨fun {a b c} p q hp hq => ?_, fun p q hp hq _ => ?_⟩
    · obtain ⟨i, hi⟩ := exists_forall_mem_of_disjoint hO hdisj p hp
      obtain ⟨j, hj⟩ := exists_forall_mem_of_disjoint hO hdisj q hq
      have hij : i = j := huniq (by simpa using hi 1) (by simpa using hj 0)
      subst hij
      rw [hΦO _ i (Path.trans_mem hi hj), hΦO p i hi, hΦO q i hj, ← op_mul]
      congr 1
      rw [mul_assoc, inv_mul_cancel_left]
    · obtain ⟨i, hi⟩ := exists_forall_mem_of_disjoint hO hdisj p hp
      obtain ⟨j, hj⟩ := exists_forall_mem_of_disjoint hO hdisj q hq
      rw [hΦO p i hi, hΦO q j hj]
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ := exists_extension hY₀ hVo hcov hcY hcV
  have hΨY : ∀ {a b : T} (p : Path a b), (∀ t, p t ∈ Y₀) → Ψ _ _ p = 1 := fun p hp => by
    rw [hΨ1 p (Or.inl hp), hΦY p hp]
  have hΨO : ∀ {a b : T} (p : Path a b) (i : ι), (∀ t, p t ∈ O i) →
      Ψ _ _ p = op (sideValue Sp b * (sideValue Sp a)⁻¹) := fun p i hp => by
    rw [hΨ1 p (Or.inr fun t => mem_iUnion.2 ⟨i, hp t⟩), hΦO p i hp]
  -- the homomorphism to the free group
  let hfun : FundamentalGroup T y₀ → FreeGroup ι := fun c =>
    Quotient.liftOn c (fun l : Path y₀ y₀ => (Ψ _ _ l).unop)
      fun l l' hl => congrArg unop (hΨ3 l l' hl)
  have hmul : ∀ c c', hfun (c * c') = hfun c * hfun c' := by
    intro c c'
    induction c using Quotient.inductionOn with | _ l =>
    induction c' using Quotient.inductionOn with | _ l' =>
    change (Ψ _ _ (l'.trans l)).unop = (Ψ _ _ l).unop * (Ψ _ _ l').unop
    rw [hΨ2, unop_mul]
  let ψ₀ : FundamentalGroup T y₀ →* FreeGroup ι := MonoidHom.mk' hfun hmul
  have hψ₀ : ∀ l : Path y₀ y₀,
      ψ₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = (Ψ _ _ l).unop :=
    fun l => rfl
  have hgen : ∀ (i : ι) {a b : T} (ζm : Path y₀ a) (κ : Path a b) (ζp : Path y₀ b),
      (∀ t, ζm t ∈ Y₀) → (∀ t, κ t ∈ O i) → (∀ t, ζp t ∈ Y₀) → a ∈ Sm i → b ∈ Sp i →
      ψ₀ (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((ζm.trans κ).trans ζp.symm))) = FreeGroup.of i := by
    intro i a b ζm κ ζp hm hκ hp ha hb
    rw [hψ₀, hΨ2, hΨ2, hΨY ζm hm, hΨY _ (Path.symm_mem hp), hΨO κ i hκ, hSmval ha, hSpval hb]
    simp
  -- base points on the two sides of every sheet, joined inside the sheet
  choose am ham using fun i => (hSmc i).nonempty
  choose bp hbp using fun i => (hSpc i).nonempty
  have hκex : ∀ i, ∃ κ : Path (am i) (bp i), ∀ t, κ t ∈ O i := fun i => by
    have hj := (hOsc i).isPathConnected.joinedIn (am i) (hSmO i (ham i)) (bp i) (hSpO i (hbp i))
    exact ⟨hj.somePath, hj.somePath_mem⟩
  choose κ hκ using hκex
  -- a path inside the sheet from its base point to each of its points
  have hωex : ∀ i (x : T), x ∈ O i → ∃ ω : Path (am i) x, (∀ t, ω t ∈ O i) ∧
      (x ∈ Sm i → ∀ t, ω t ∈ Sm i) ∧
      (x ∈ Sp i → ∃ ν : Path (bp i) x, (∀ t, ν t ∈ Sp i) ∧ ω = (κ i).trans ν) := by
    intro i x hx
    by_cases hxm : x ∈ Sm i
    · have hj := (hSmc i).joinedIn (am i) (ham i) x hxm
      exact ⟨hj.somePath, fun t => hSmO i (hj.somePath_mem t), fun _ => hj.somePath_mem,
        fun hxp => absurd hxp fun h => (hSdisj i).le_bot ⟨hxm, h⟩⟩
    by_cases hxp : x ∈ Sp i
    · have hj := (hSpc i).joinedIn (bp i) (hbp i) x hxp
      exact ⟨(κ i).trans hj.somePath,
        Path.trans_mem (hκ i) fun t => hSpO i (hj.somePath_mem t),
        fun h => absurd h hxm, fun _ => ⟨hj.somePath, hj.somePath_mem, rfl⟩⟩
    · have hj := (hOsc i).isPathConnected.joinedIn (am i) (hSmO i (ham i)) x hx
      exact ⟨hj.somePath, hj.somePath_mem, fun h => absurd h hxm, fun h => absurd h hxp⟩
  choose ω hωO hωm hωp using hωex
  -- paths from the base point to all points
  have hpYex : ∀ x : T, x ∈ Y₀ → ∃ p : Path y₀ x, (∀ t, p t ∈ Y₀) ∧ (x = y₀ → ∀ t, p t = y₀) := by
    intro x hx
    by_cases hxy : x = y₀
    · subst hxy
      exact ⟨Path.refl x, fun _ => hx, fun _ _ => rfl⟩
    · have hj := hY₀sc.isPathConnected.joinedIn y₀ hy₀ x hx
      exact ⟨hj.somePath, hj.somePath_mem, fun h => absurd h hxy⟩
  choose pY hpY1 hpY2 using hpYex
  have hηex : ∀ x : T, ∃ p : Path y₀ x, (∀ hx : x ∈ Y₀, p = pY x hx) ∧
      (x ∉ Y₀ → ∃ i, ∃ hx : x ∈ O i, p = (pY (am i) (hSmY i (ham i))).trans (ω i x hx)) := by
    intro x
    by_cases hx : x ∈ Y₀
    · exact ⟨pY x hx, fun _ => rfl, fun h => absurd hx h⟩
    · have hxV : x ∈ ⋃ i, O i := by
        have : x ∈ Y₀ ∪ ⋃ i, O i := by rw [hcov]; trivial
        exact this.resolve_left hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hxV
      exact ⟨(pY (am i) (hSmY i (ham i))).trans (ω i x hi), fun h => absurd h hx,
        fun _ => ⟨i, hi, rfl⟩⟩
  choose η hηY hηO using hηex
  have hηmem : ∀ x ∈ Y₀, ∀ t, η x t ∈ Y₀ := fun x hx t => by
    rw [hηY x hx]
    exact hpY1 x hx t
  have hη₀ : η y₀ = Path.refl y₀ := by
    rw [hηY y₀ hy₀]
    exact Path.ext (funext (hpY2 y₀ hy₀ rfl))
  -- the generators and the homomorphism from the free group
  let g : ι → FundamentalGroup T y₀ := fun i =>
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η (κ i)))
  let φ₀ : FreeGroup ι →* FundamentalGroup T y₀ := FreeGroup.lift g
  have hψg : ∀ i, ψ₀ (g i) = FreeGroup.of i := by
    intro i
    change ψ₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η (κ i)))) = _
    unfold conjLoop
    rw [hψ₀, hΨ2, hΨ2, hΨY _ (hηmem _ (hSmY i (ham i))),
      hΨY _ (Path.symm_mem (hηmem _ (hSpY i (hbp i)))), hΨO (κ i) i (hκ i), hSmval (ham i),
      hSpval (hbp i)]
    simp
  have h1 : ψ₀.comp φ₀ = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    change ψ₀ (FreeGroup.lift g (FreeGroup.of i)) = FreeGroup.of i
    rw [FreeGroup.lift_apply_of, hψg]
  -- the two functions on paths that are compared
  let Θ₁ : ∀ a b : T, Path a b → (FundamentalGroup T y₀)ᵐᵒᵖ := fun a b p =>
    op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η p)))
  let Θ₂ : ∀ a b : T, Path a b → (FundamentalGroup T y₀)ᵐᵒᵖ := fun a b p =>
    op (φ₀ (Ψ a b p).unop)
  have hΘ₁mul : ∀ {a b c : T} (p : Path a b) (q : Path b c),
      Θ₁ _ _ (p.trans q) = Θ₁ _ _ p * Θ₁ _ _ q := by
    intro a b c p q
    change op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (conjLoop η (p.trans q)))) =
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η p))) *
        op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η q)))
    rw [← op_mul, FundamentalGroup.mul_def]
    exact congrArg op
      (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.conj_trans _ _ _ _ _))
  have hΘ₁hom : ∀ {a b : T} (p q : Path a b), p.Homotopic q → Θ₁ _ _ p = Θ₁ _ _ q := by
    intro a b p q hpq
    exact congrArg (fun c => op (FundamentalGroup.fromPath c))
      (Path.Homotopic.Quotient.eq.2
        ((Path.Homotopic.refl _).hcomp (hpq.hcomp (Path.Homotopic.refl _))))
  have hΘ₂mul : ∀ {a b c : T} (p : Path a b) (q : Path b c),
      Θ₂ _ _ (p.trans q) = Θ₂ _ _ p * Θ₂ _ _ q := by
    intro a b c p q
    change op (φ₀ (Ψ _ _ (p.trans q)).unop) = op (φ₀ (Ψ _ _ p).unop) * op (φ₀ (Ψ _ _ q).unop)
    rw [hΨ2, unop_mul, map_mul, op_mul]
  have hΘ₂hom : ∀ {a b : T} (p q : Path a b), p.Homotopic q → Θ₂ _ _ p = Θ₂ _ _ q := by
    intro a b p q hpq
    change op (φ₀ (Ψ _ _ p).unop) = op (φ₀ (Ψ _ _ q).unop)
    rw [hΨ3 p q hpq]
  have hΘ₁one : ∀ (l : Path y₀ y₀), l.Homotopic (Path.refl y₀) →
      op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        (1 : (FundamentalGroup T y₀)ᵐᵒᵖ) := by
    intro l hl
    rw [Path.Homotopic.Quotient.eq.2 hl]
    rfl
  -- agreement on the paths inside `Y₀`
  have hagY : ∀ {a b : T} (p : Path a b), (∀ t, p t ∈ Y₀) → Θ₁ _ _ p = Θ₂ _ _ p := by
    intro a b p hp
    have e1 : Θ₁ _ _ p = 1 := hΘ₁one _
      (Path.Homotopic.of_forall_mem_of_isSimplyConnected hY₀sc _ _ (conjLoop_mem hηmem hp)
        fun _ => hy₀)
    have e2 : Θ₂ _ _ p = 1 := by
      change op (φ₀ (Ψ _ _ p).unop) = 1
      rw [hΨY p hp, unop_one, map_one, op_one]
    rw [e1, e2]
  -- agreement on the paths inside a sheet
  have hagO : ∀ (i : ι) {a b : T} (p : Path a b), (∀ t, p t ∈ O i) → Θ₁ _ _ p = Θ₂ _ _ p := by
    intro i a b p hp
    refine eq_of_forall_eq_of_isSimplyConnected hΘ₁mul hΘ₁hom hΘ₂mul hΘ₂hom (hOsc i) (ω i)
      (hωO i) (fun x hx => ?_) p hp
    by_cases hxm : x ∈ Sm i
    · exact hagY _ fun t => hSmY i (hωm i x hx hxm t)
    by_cases hxp : x ∈ Sp i
    · obtain ⟨ν, hν, hνω⟩ := hωp i x hx hxp
      rw [hνω, hΘ₁mul, hΘ₂mul, hagY ν fun t => hSpY i (hν t)]
      congr 1
      change op (g i) = op (φ₀ (Ψ _ _ (κ i)).unop)
      rw [hΨO (κ i) i (hκ i), hSmval (ham i), hSpval (hbp i), unop_op, inv_one, mul_one]
      change op (g i) = op (FreeGroup.lift g (FreeGroup.of i))
      rw [FreeGroup.lift_apply_of]
    · have hxY : x ∉ Y₀ := fun h => by
        have : x ∈ Sm i ∪ Sp i := by rw [← hside]; exact ⟨hx, h⟩
        exact this.elim hxm hxp
      obtain ⟨j, hj, hηx⟩ := hηO x hxY
      have hij : i = j := huniq hx hj
      subst hij
      have e1 : Θ₁ _ _ (ω i x hx) = 1 := by
        refine hΘ₁one _ ?_
        unfold conjLoop
        rw [hηx, hηY (am i) (hSmY i (ham i))]
        exact homotopic_refl_of_trans _ _
      have e2 : Θ₂ _ _ (ω i x hx) = 1 := by
        change op (φ₀ (Ψ _ _ (ω i x hx)).unop) = 1
        rw [hΨO _ i (hωO i x hx), hSmval (ham i), hYval hxY, unop_op, inv_one, mul_one, map_one,
          op_one]
      rw [e1, e2]
  have hag : ∀ {a b : T} (p : Path a b), ((∀ t, p t ∈ Y₀) ∨ ∀ t, p t ∈ ⋃ i, O i) →
      Θ₁ _ _ p = Θ₂ _ _ p := by
    intro a b p hp
    rcases hp with hp | hp
    · exact hagY p hp
    · obtain ⟨i, hi⟩ := exists_forall_mem_of_disjoint hO hdisj p hp
      exact hagO i p hi
  have key := fun (l : Path y₀ y₀) =>
    extension_unique hY₀ hVo hcov hΘ₁mul hΘ₁hom hΘ₂mul hΘ₂hom hag l
  have hconj : ∀ l : Path y₀ y₀, (conjLoop η l).Homotopic l := by
    intro l
    unfold conjLoop
    rw [hη₀]
    exact Path.Homotopic.refl_conj l
  have h2 : φ₀.comp ψ₀ = MonoidHom.id _ := by
    refine MonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with | _ l =>
    have e := congrArg unop (key l)
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjLoop η l)) =
      φ₀ (Ψ _ _ l).unop at e
    rw [Path.Homotopic.Quotient.eq.2 (hconj l)] at e
    exact e.symm
  exact ⟨MonoidHom.toMulEquiv ψ₀ φ₀ h2 h1, Ψ, hΨ2, hΨ3, hΨY, fun i _ _ p hp => hΨO p i hp, hψ₀,
    hgen⟩

/-- **A space cut open along disjoint sheets has a free fundamental group.**  Let the space `T`
be the union of an open simply connected set `Y₀` and of pairwise disjoint open simply connected
sets `O i`, each of which meets `Y₀` in two disjoint open path-connected sets `Sm i` and `Sp i`.
Then the fundamental group of `T` at a point of `Y₀` is free on the index set, the generator `i`
being the class of every loop that runs inside `Y₀` to a point of `Sm i`, then inside `O i` to a
point of `Sp i`, and back inside `Y₀`. -/
theorem exists_mulEquiv_freeGroup_of_sheets_univ (hY₀ : IsOpen Y₀) (hO : ∀ i, IsOpen (O i))
    (hcov : Y₀ ∪ ⋃ i, O i = univ)
    (hY₀sc : IsSimplyConnected Y₀) (hOsc : ∀ i, IsSimplyConnected (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hSm : ∀ i, IsOpen (Sm i)) (hSp : ∀ i, IsOpen (Sp i))
    (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i) (hSdisj : ∀ i, Disjoint (Sm i) (Sp i))
    (hSmc : ∀ i, IsPathConnected (Sm i)) (hSpc : ∀ i, IsPathConnected (Sp i))
    {y₀ : T} (hy₀ : y₀ ∈ Y₀) :
    ∃ ψ : FundamentalGroup T y₀ ≃* FreeGroup ι,
      ∀ (i : ι) {a b : T} (ζm : Path y₀ a) (κ : Path a b) (ζp : Path y₀ b),
        (∀ t, ζm t ∈ Y₀) → (∀ t, κ t ∈ O i) → (∀ t, ζp t ∈ Y₀) → a ∈ Sm i → b ∈ Sp i →
        ψ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk ((ζm.trans κ).trans ζp.symm))) = FreeGroup.of i := by
  obtain ⟨ψ, -, -, -, -, -, -, hψ⟩ := exists_mulEquiv_cocycle_of_sheets_univ hY₀ hO hcov hY₀sc
    hOsc hdisj hSm hSp hside hSdisj hSmc hSpc hy₀
  exact ⟨ψ, hψ⟩

end Univ

section Ambient

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {Y₀ : Set X} {O Sm Sp : ι → Set X}

/-- **A union of open sets cut open along disjoint sheets has a free fundamental group.**  Let
`Y₀` be an open simply connected subset of a space `X` and let `O i` be pairwise disjoint open
simply connected subsets, each of which meets `Y₀` in two disjoint open path-connected sets
`Sm i` and `Sp i`.  Then the fundamental group of the subspace `Y₀ ∪ ⋃ i, O i` at a point of `Y₀`
is free on the index set, the generator `i` being the class of every loop that runs inside `Y₀`
to a point of `Sm i`, then inside `O i` to a point of `Sp i`, and back inside `Y₀`. -/
theorem exists_mulEquiv_freeGroup_of_sheets (hY₀ : IsOpen Y₀) (hO : ∀ i, IsOpen (O i))
    (hY₀sc : IsSimplyConnected Y₀) (hOsc : ∀ i, IsSimplyConnected (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hSm : ∀ i, IsOpen (Sm i)) (hSp : ∀ i, IsOpen (Sp i))
    (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i) (hSdisj : ∀ i, Disjoint (Sm i) (Sp i))
    (hSmc : ∀ i, IsPathConnected (Sm i)) (hSpc : ∀ i, IsPathConnected (Sp i))
    {y₀ : X} (hy₀ : y₀ ∈ Y₀) :
    ∃ ψ : FundamentalGroup ↥(Y₀ ∪ ⋃ i, O i) ⟨y₀, mem_union_left _ hy₀⟩ ≃* FreeGroup ι,
      ∀ (i : ι) {a b : X} (ζm : Path y₀ a) (κ : Path a b) (ζp : Path y₀ b),
        (∀ t, ζm t ∈ Y₀) → (∀ t, κ t ∈ O i) → (∀ t, ζp t ∈ Y₀) → a ∈ Sm i → b ∈ Sp i →
        ∀ hl : ∀ t, ((ζm.trans κ).trans ζp.symm) t ∈ Y₀ ∪ ⋃ i, O i,
          ψ (VanKampen.loopClass (mem_union_left _ hy₀) ((ζm.trans κ).trans ζp.symm) hl) =
            FreeGroup.of i := by
  have hemb : IsEmbedding (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) := IsEmbedding.subtypeVal
  have himg : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i →
      (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) '' (Subtype.val ⁻¹' s) = s := fun s hs => by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hs
  have hsc : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i → IsSimplyConnected s →
      IsSimplyConnected ((Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' s) := fun s hs h => by
    rw [← hemb.isSimplyConnected_image, himg s hs]
    exact h
  have hpc : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i → IsPathConnected s →
      IsPathConnected ((Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' s) := fun s hs h => by
    rw [hemb.isInducing.isPathConnected_iff, himg s hs]
    exact h
  have hYW : Y₀ ⊆ Y₀ ∪ ⋃ i, O i := subset_union_left
  have hOW : ∀ i, O i ⊆ Y₀ ∪ ⋃ i, O i := fun i => (subset_iUnion O i).trans subset_union_right
  have hSmW : ∀ i, Sm i ⊆ Y₀ ∪ ⋃ i, O i := fun i x hx =>
    hYW (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inl hx).2
  have hSpW : ∀ i, Sp i ⊆ Y₀ ∪ ⋃ i, O i := fun i x hx =>
    hYW (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).2
  have hcov : (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' Y₀ ∪
      ⋃ i, (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' O i = univ := by
    rw [← preimage_iUnion, ← preimage_union]
    exact eq_univ_of_forall fun x => x.2
  obtain ⟨ψ, hψ⟩ := exists_mulEquiv_freeGroup_of_sheets_univ
    (hY₀.preimage continuous_subtype_val) (fun i => (hO i).preimage continuous_subtype_val)
    hcov (hsc Y₀ hYW hY₀sc) (fun i => hsc (O i) (hOW i) (hOsc i))
    (fun i j hij => (hdisj i j hij).preimage _)
    (fun i => (hSm i).preimage continuous_subtype_val)
    (fun i => (hSp i).preimage continuous_subtype_val)
    (fun i => by rw [← preimage_inter, hside, preimage_union])
    (fun i => (hSdisj i).preimage _)
    (fun i => hpc (Sm i) (hSmW i) (hSmc i)) (fun i => hpc (Sp i) (hSpW i) (hSpc i))
    (y₀ := ⟨y₀, mem_union_left _ hy₀⟩) hy₀
  refine ⟨ψ, fun i a b ζm κ ζp hm hκ hp ha hb hl => ?_⟩
  have hmW : ∀ t, ζm t ∈ Y₀ ∪ ⋃ i, O i := fun t => hYW (hm t)
  have hκW : ∀ t, κ t ∈ Y₀ ∪ ⋃ i, O i := fun t => hOW i (hκ t)
  have hpW : ∀ t, ζp t ∈ Y₀ ∪ ⋃ i, O i := fun t => hYW (hp t)
  have e := hψ i (ζm.subtypeMk hmW) (κ.subtypeMk hκW) (ζp.subtypeMk hpW) (fun t => hm t)
    (fun t => hκ t) (fun t => hp t) ha hb
  unfold VanKampen.loopClass
  rw [Path.subtypeMk_trans (ζm.trans κ) ζp.symm (Path.trans_mem hmW hκW) (Path.symm_mem hpW),
    Path.subtypeMk_trans ζm κ hmW hκW, Path.subtypeMk_symm ζp hpW]
  exact e

omit [TopologicalSpace X] in
/-- The value of a point of a subspace with respect to the traces of the sets `Sp i` is its
value in the ambient space, when the sets `Sp i` are pairwise disjoint. -/
theorem sideValue_preimage_val (hSp : ∀ i j (x : X), x ∈ Sp i → x ∈ Sp j → i = j) {W : Set X}
    (x : W) : sideValue (fun i => (Subtype.val : W → X) ⁻¹' Sp i) x = sideValue Sp x.1 := by
  by_cases h : ∃ i, x.1 ∈ Sp i
  · obtain ⟨i, hi⟩ := h
    rw [sideValue_of_mem hSp hi,
      sideValue_of_mem (Sp := fun i => (Subtype.val : W → X) ⁻¹' Sp i)
        (fun i j y hi hj => hSp i j y.1 hi hj) (show x ∈ Subtype.val ⁻¹' Sp i from hi)]
  · rw [sideValue_of_forall_notMem fun i hi => h ⟨i, hi⟩,
      sideValue_of_forall_notMem (Sp := fun i => (Subtype.val : W → X) ⁻¹' Sp i)
        fun i hi => h ⟨i, hi⟩]

/-- **A union of open sets cut open along disjoint sheets has a free fundamental group, with its
crossing function.**  In the situation of
`FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets`, there are an isomorphism `ψ` from the
fundamental group of `Y₀ ∪ ⋃ i, O i` to the free group on the index set and a function `Ψ` on
the paths of the ambient space, with values in the opposite group, with the following
properties on the paths inside `Y₀ ∪ ⋃ i, O i`: `Ψ` is multiplicative on composable paths and
invariant under homotopy inside this set, it is `1` on the paths inside `Y₀`, it is the quotient
of the values of the end point and of the starting point on the paths inside one `O i`, and it
computes `ψ` on loops.  So the image under `ψ` of a loop that is cut into pieces inside `Y₀` or
inside one `O i` is read off from the sides on which the pieces inside the sets `O i` start and
end. -/
theorem exists_mulEquiv_cocycle_of_sheets (hY₀ : IsOpen Y₀) (hO : ∀ i, IsOpen (O i))
    (hY₀sc : IsSimplyConnected Y₀) (hOsc : ∀ i, IsSimplyConnected (O i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j))
    (hSm : ∀ i, IsOpen (Sm i)) (hSp : ∀ i, IsOpen (Sp i))
    (hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i) (hSdisj : ∀ i, Disjoint (Sm i) (Sp i))
    (hSmc : ∀ i, IsPathConnected (Sm i)) (hSpc : ∀ i, IsPathConnected (Sp i))
    {y₀ : X} (hy₀ : y₀ ∈ Y₀) :
    ∃ (ψ : FundamentalGroup ↥(Y₀ ∪ ⋃ i, O i) ⟨y₀, mem_union_left _ hy₀⟩ ≃* FreeGroup ι)
      (Ψ : ∀ a b : X, Path a b → (FreeGroup ι)ᵐᵒᵖ),
      (∀ {a b c : X} (p : Path a b) (q : Path b c), (∀ t, p t ∈ Y₀ ∪ ⋃ i, O i) →
        (∀ t, q t ∈ Y₀ ∪ ⋃ i, O i) → Ψ _ _ (p.trans q) = Ψ _ _ p * Ψ _ _ q) ∧
      (∀ {a b : X} (p q : Path a b) (hp : ∀ t, p t ∈ Y₀ ∪ ⋃ i, O i)
        (hq : ∀ t, q t ∈ Y₀ ∪ ⋃ i, O i), (p.subtypeMk hp).Homotopic (q.subtypeMk hq) →
        Ψ _ _ p = Ψ _ _ q) ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ Y₀) → Ψ _ _ p = 1) ∧
      (∀ (i : ι) {a b : X} (p : Path a b), (∀ t, p t ∈ O i) →
        Ψ _ _ p = op (sideValue Sp b * (sideValue Sp a)⁻¹)) ∧
      ∀ (l : Path y₀ y₀) (hl : ∀ t, l t ∈ Y₀ ∪ ⋃ i, O i),
        ψ (VanKampen.loopClass (mem_union_left _ hy₀) l hl) = (Ψ _ _ l).unop := by
  classical
  have hemb : IsEmbedding (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) := IsEmbedding.subtypeVal
  have himg : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i →
      (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) '' (Subtype.val ⁻¹' s) = s := fun s hs => by
    rw [Subtype.image_preimage_coe]
    exact inter_eq_right.2 hs
  have hsc : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i → IsSimplyConnected s →
      IsSimplyConnected ((Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' s) := fun s hs h => by
    rw [← hemb.isSimplyConnected_image, himg s hs]
    exact h
  have hpc : ∀ s : Set X, s ⊆ Y₀ ∪ ⋃ i, O i → IsPathConnected s →
      IsPathConnected ((Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' s) := fun s hs h => by
    rw [hemb.isInducing.isPathConnected_iff, himg s hs]
    exact h
  have hYW : Y₀ ⊆ Y₀ ∪ ⋃ i, O i := subset_union_left
  have hOW : ∀ i, O i ⊆ Y₀ ∪ ⋃ i, O i := fun i => (subset_iUnion O i).trans subset_union_right
  have hSmW : ∀ i, Sm i ⊆ Y₀ ∪ ⋃ i, O i := fun i x hx =>
    hYW (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inl hx).2
  have hSpW : ∀ i, Sp i ⊆ Y₀ ∪ ⋃ i, O i := fun i x hx =>
    hYW (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).2
  have hSpO : ∀ i, Sp i ⊆ O i := fun i x hx =>
    (show x ∈ O i ∩ Y₀ by rw [hside]; exact Or.inr hx).1
  have hSpuniq : ∀ i j (x : X), x ∈ Sp i → x ∈ Sp j → i = j := fun i j x hi hj => by
    by_contra h
    exact (hdisj i j h).le_bot ⟨hSpO i hi, hSpO j hj⟩
  have hcov : (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' Y₀ ∪
      ⋃ i, (Subtype.val : ↥(Y₀ ∪ ⋃ i, O i) → X) ⁻¹' O i = univ := by
    rw [← preimage_iUnion, ← preimage_union]
    exact eq_univ_of_forall fun x => x.2
  obtain ⟨ψ, Ψ', h2, h3, hY, hOv, hψ, -⟩ := exists_mulEquiv_cocycle_of_sheets_univ
    (hY₀.preimage continuous_subtype_val) (fun i => (hO i).preimage continuous_subtype_val)
    hcov (hsc Y₀ hYW hY₀sc) (fun i => hsc (O i) (hOW i) (hOsc i))
    (fun i j hij => (hdisj i j hij).preimage _)
    (fun i => (hSm i).preimage continuous_subtype_val)
    (fun i => (hSp i).preimage continuous_subtype_val)
    (fun i => by rw [← preimage_inter, hside, preimage_union])
    (fun i => (hSdisj i).preimage _)
    (fun i => hpc (Sm i) (hSmW i) (hSmc i)) (fun i => hpc (Sp i) (hSpW i) (hSpc i))
    (y₀ := ⟨y₀, mem_union_left _ hy₀⟩) hy₀
  have hΨX : ∀ {a b : X} (p : Path a b) (h : ∀ t, p t ∈ Y₀ ∪ ⋃ i, O i),
      (if h : ∀ t, p t ∈ Y₀ ∪ ⋃ i, O i then Ψ' _ _ (p.subtypeMk h) else 1) =
        Ψ' _ _ (p.subtypeMk h) := fun p h => dif_pos h
  refine ⟨ψ, fun a b p => if h : ∀ t, p t ∈ Y₀ ∪ ⋃ i, O i then Ψ' _ _ (p.subtypeMk h) else 1,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c p q hp hq
    change dite _ _ _ = dite _ _ _ * dite _ _ _
    rw [hΨX _ (Path.trans_mem hp hq), hΨX p hp, hΨX q hq, Path.subtypeMk_trans p q hp hq, h2]
  · intro a b p q hp hq hpq
    change dite _ _ _ = dite _ _ _
    rw [hΨX p hp, hΨX q hq]
    exact h3 _ _ hpq
  · intro a b p hp
    change dite _ _ _ = _
    rw [hΨX p fun t => hYW (hp t)]
    exact hY _ fun t => hp t
  · intro i a b p hp
    change dite _ _ _ = _
    rw [hΨX p fun t => hOW i (hp t), hOv i _ fun t => hp t, sideValue_preimage_val hSpuniq,
      sideValue_preimage_val hSpuniq]
  · intro l hl
    change _ = unop (dite _ _ _)
    rw [hΨX l hl]
    exact hψ _

end Ambient

end FundamentalGroup
