import Canon.Published2.ConjugacyGrowth

/-!
# Growth of conjugacy classes: change of generators, loops

The growth bound of an endomorphism does not depend on the finite generating set, and that of the
free loops of a path-connected space is the one of the induced endomorphism of the fundamental
group, for any base point and any path that joins it to its image.
-/

namespace Published2

variable {G H : Type*} [Group G] [Group H] {S : Set G} {T : Set H}

/-- An element has length at most `m` when a word of at most `m` letters represents it. -/
theorem wordLength_le_iff {x : G} {m : ℕ} : wordLength S x ≤ m ↔
    ∃ w : List G, w.length ≤ m ∧ (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = x := by
  constructor
  · intro h
    obtain ⟨w, hw, hw', hx⟩ : wordLength S x ∈ {n : ℕ∞ | ∃ w : List G, (w.length : ℕ∞) = n ∧
        (∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) ∧ w.prod = x} :=
      csInf_mem <| Set.nonempty_iff_ne_empty.2 fun he => ENat.natCast_ne_top m <| top_le_iff.1 <| by
        rwa [wordLength, he, sInf_empty] at h
    exact ⟨w, Nat.cast_le.1 (hw.trans_le h), hw', hx⟩
  · rintro ⟨w, hw, hw', hx⟩
    exact (show wordLength S x ≤ w.length from sInf_le ⟨w, rfl, hw', hx⟩).trans (Nat.cast_le.2 hw)

/-- A class has length at most `m` when one of its elements has. -/
theorem conjugacyLength_le_iff {x : G} {m : ℕ} : conjugacyLength S (ConjClasses.mk x) ≤ m ↔
    ∃ y, IsConj x y ∧ wordLength S y ≤ m := by
  constructor
  · intro h
    obtain ⟨y, hy, h'⟩ : conjugacyLength S (ConjClasses.mk x) ∈
        wordLength S '' (ConjClasses.mk x).carrier :=
      csInf_mem ⟨_, x, ConjClasses.mem_carrier_mk, rfl⟩
    exact ⟨y, ConjClasses.mk_eq_mk_iff_isConj.1 (ConjClasses.mem_carrier_iff_mk_eq.1 hy).symm,
      h'.trans_le h⟩
  · rintro ⟨y, hy, h⟩
    exact (show conjugacyLength S (ConjClasses.mk x) ≤ wordLength S y from
      sInf_le ⟨y, ConjClasses.mem_carrier_iff_mk_eq.2 (ConjClasses.mk_eq_mk_iff_isConj.2 hy).symm,
        rfl⟩).trans h

/-- A homomorphism multiplies lengths at most by the largest length of the image of a generator. -/
theorem wordLength_map_le (f : G →* H) {k m : ℕ} (hf : ∀ s ∈ S, wordLength T (f s) ≤ k) {x : G}
    (hx : wordLength S x ≤ m) : wordLength T (f x) ≤ (k * m : ℕ) := by
  obtain ⟨w, hw, hw', rfl⟩ := wordLength_le_iff.1 hx
  refine wordLength_le_iff.2 ?_
  suffices h : ∃ v : List H, v.length ≤ k * w.length ∧ (∀ t ∈ v, t ∈ T ∨ t⁻¹ ∈ T) ∧
      v.prod = f w.prod from
    h.imp fun v hv => ⟨hv.1.trans (Nat.mul_le_mul_left k hw), hv.2⟩
  clear hx hw
  induction w with
  | nil => exact ⟨[], by simp, by simp, by simp⟩
  | cons s w ih =>
    obtain ⟨v, hv, hv', hvw⟩ := ih fun t ht => hw' t (List.mem_cons_of_mem s ht)
    obtain ⟨u, hu, hu', hus⟩ : ∃ u : List H, u.length ≤ k ∧ (∀ t ∈ u, t ∈ T ∨ t⁻¹ ∈ T) ∧
        u.prod = f s := by
      rcases hw' s List.mem_cons_self with hs | hs
      · exact wordLength_le_iff.1 (hf s hs)
      · obtain ⟨u, hu, hu', hus⟩ := wordLength_le_iff.1 (hf _ hs)
        refine ⟨(u.map (·⁻¹)).reverse, by simpa using hu, fun t ht => ?_, ?_⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
          rw [inv_inv]
          exact (hu' a ha).symm
        · rw [← List.prod_inv_reverse, hus, map_inv, inv_inv]
    refine ⟨u ++ v, ?_, fun t ht => (List.mem_append.1 ht).elim (hu' t) (hv' t), ?_⟩
    · rw [List.length_append, List.length_cons, Nat.mul_succ, add_comm]
      exact Nat.add_le_add hv hu
    · rw [List.prod_append, List.prod_cons, map_mul, hus, hvw]

/-- Every element has finite length for a set of generators. -/
theorem exists_wordLength_le (hS : Subgroup.closure S = ⊤) (x : G) :
    ∃ k : ℕ, wordLength S x ≤ k := by
  have hx : x ∈ Submonoid.closure (S ∪ S⁻¹) := by
    rw [← Subgroup.closure_toSubmonoid, hS]
    exact Submonoid.mem_top x
  obtain ⟨w, hw, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
  exact ⟨w.length, wordLength_le_iff.2 ⟨w, le_rfl, hw, rfl⟩⟩

/-- A homomorphism from a group with finitely many generators multiplies lengths at most by a
constant. -/
theorem exists_wordLength_map_le (f : G →* H) (hS : S.Finite) (hT : Subgroup.closure T = ⊤) :
    ∃ k : ℕ, ∀ (x : G) (m : ℕ), wordLength S x ≤ m → wordLength T (f x) ≤ (k * m : ℕ) := by
  choose l hl using fun x => exists_wordLength_le hT (f x)
  obtain ⟨k, hk⟩ := (hS.image l).bddAbove
  exact ⟨k, fun x m => wordLength_map_le f fun s hs =>
    (hl s).trans (Nat.cast_le.2 (hk (Set.mem_image_of_mem l hs)))⟩

/-- The growth bound holds for every set of generators. -/
theorem ConjugacyGrowthLE.exists_le {θ : G →* G} {r : ℝ} (h : ConjugacyGrowthLE θ r)
    (hS : Subgroup.closure S = ⊤) (g : G) : ∃ C : ℝ, ∀ n : ℕ, ∃ m : ℕ,
      conjugacyLength S (ConjClasses.mk (θ^[n] g)) ≤ m ∧ m ≤ C * r ^ n := by
  obtain ⟨R, hR, -, h⟩ := h
  obtain ⟨k, hk⟩ := exists_wordLength_map_le (MonoidHom.id G) hR hS
  obtain ⟨C, hC⟩ := h g
  refine ⟨k * C, fun n => ?_⟩
  obtain ⟨m, hm, hm'⟩ := hC n
  obtain ⟨y, hy, hym⟩ := conjugacyLength_le_iff.1 hm
  refine ⟨k * m, conjugacyLength_le_iff.2 ⟨y, hy, hk y m hym⟩, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hm' k.cast_nonneg

/-- An isomorphism sends generators to generators and keeps the lengths. -/
theorem wordLength_image_le (e : G ≃* H) {x : G} {m : ℕ} (hx : wordLength S x ≤ m) :
    wordLength (e '' S) (e x) ≤ m := by
  have h := wordLength_map_le (T := e '' S) e.toMonoidHom (k := 1)
    (fun s hs => wordLength_le_iff.2 ⟨[e s], le_rfl, by simp [hs], by simp⟩) hx
  rwa [one_mul] at h

/-- The image of a generating set under an isomorphism generates. -/
theorem closure_image_eq_top (e : G ≃* H) (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (e '' S) = ⊤ := by
  have h := MonoidHom.map_closure e.toMonoidHom S
  rw [hS, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 e.surjective] at h
  exact h.symm

/-- Endomorphisms that correspond under an isomorphism of groups have the same growth. -/
theorem ConjugacyGrowthLE.congr {θ : G →* G} {θ' : H →* H} {r : ℝ} (h : ConjugacyGrowthLE θ r)
    (e : G ≃* H) (he : ∀ g, e (θ g) = θ' (e g)) : ConjugacyGrowthLE θ' r := by
  obtain ⟨S, hS, hS', h⟩ := h
  refine ⟨e '' S, hS.image e, closure_image_eq_top e hS', fun g => ?_⟩
  obtain ⟨C, hC⟩ := h (e.symm g)
  refine ⟨C, fun n => ?_⟩
  obtain ⟨m, hm, hm'⟩ := hC n
  obtain ⟨y, hy, hym⟩ := conjugacyLength_le_iff.1 hm
  refine ⟨m, conjugacyLength_le_iff.2 ⟨e y, ?_, wordLength_image_le e hym⟩, hm'⟩
  have hn : e (θ^[n] (e.symm g)) = θ'^[n] g := by
    rw [Function.Semiconj.iterate_right (f := e) he n, e.apply_symm_apply]
  rw [← hn]
  exact e.toMonoidHom.map_isConj hy

section Loop

open CategoryTheory FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a path as an arrow of the fundamental groupoid. -/
private def arrow {x y : X} (p : Path x y) : FundamentalGroupoid.mk x ⟶ .mk y := ⟦p⟧

/-- Transport of loops along a path is conjugation by its class. -/
private theorem transport_apply {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath p g = Groupoid.inv (arrow p) ≫ g ≫ arrow p :=
  rfl

/-- Transports along two paths are conjugate. -/
theorem isConj_transport {x y : X} (p q : Path x y) (g : FundamentalGroup X x) :
    IsConj (fundamentalGroupMulEquivOfPath p g) (fundamentalGroupMulEquivOfPath q g) := by
  refine isConj_iff.2 ⟨Groupoid.inv (arrow p) ≫ arrow q, ?_⟩
  rw [transport_apply, transport_apply]
  change Groupoid.inv (_ ≫ _) ≫ (_ ≫ _ ≫ _) ≫ _ ≫ _ = _
  simp

/-- A loop that is conjugate to a transported one is itself a transported one. -/
theorem exists_transport_eq {x y : X} (p : Path x y) (g : FundamentalGroup X x)
    {h : FundamentalGroup X y} (hg : IsConj (fundamentalGroupMulEquivOfPath p g) h) :
    ∃ q : Path x y, fundamentalGroupMulEquivOfPath q g = h := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hg
  obtain ⟨q, hq⟩ : ∃ q, arrow q = arrow p ≫ c := Quotient.exists_rep _
  refine ⟨q, ?_⟩
  rw [transport_apply, transport_apply, hq]
  change _ = Groupoid.inv _ ≫ (_ ≫ _ ≫ _) ≫ _
  simp

/-- Transport along a composite path. -/
theorem transport_trans {x y z : X} (p : Path x y) (q : Path y z) (g : FundamentalGroup X x) :
    fundamentalGroupMulEquivOfPath (p.trans q) g =
      fundamentalGroupMulEquivOfPath q (fundamentalGroupMulEquivOfPath p g) := by
  have h : arrow (p.trans q) = arrow p ≫ arrow q := rfl
  rw [transport_apply, transport_apply, transport_apply, h]
  simp

/-- A continuous map commutes with transport. -/
theorem map_transport (f : C(X, Y)) {x y : X} (p : Path x y) (g : FundamentalGroup X x) :
    map f y (fundamentalGroupMulEquivOfPath p g) =
      fundamentalGroupMulEquivOfPath (p.map f.continuous) (map f x g) := by
  have h : arrow (p.map f.continuous) = (FundamentalGroupoid.map f).map (arrow p) := rfl
  rw [transport_apply, transport_apply, h]
  change (FundamentalGroupoid.map f).map (_ ≫ _ ≫ _) = _ ≫ (FundamentalGroupoid.map f).map g ≫ _
  rw [Functor.map_comp, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv,
    ← Groupoid.inv_eq_inv]
  rfl

/-- The endomorphism of the fundamental group induced by a map and a path from the image of the base
point to the base point. -/
noncomputable def inducedEnd (f : C(X, X)) {x : X} (p : Path (f x) x) :
    FundamentalGroup X x →* FundamentalGroup X x :=
  (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (map f x)

/-- The iterates of the induced endomorphism are those of the map, transported along a path. -/
theorem exists_iterate_inducedEnd (f : C(X, X)) {x : X} (p : Path (f x) x) (n : ℕ) :
    ∃ q : Path (f^[n] x) x, ∀ g, (inducedEnd f p)^[n] g =
      fundamentalGroupMulEquivOfPath q (map ⟨f^[n], f.continuous.iterate n⟩ x g) := by
  induction n with
  | zero =>
    refine ⟨.refl x, fun g => ?_⟩
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    exact ((transport_apply (.refl x) ⟦γ⟧).trans (by
      have h : arrow (.refl x) = 𝟙 _ := rfl
      rw [h]
      simp)).symm
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨(p.map (f.continuous.iterate n)).trans q, fun g => ?_⟩
    refine (hq _).trans ((congrArg _ (map_transport ⟨f^[n], f.continuous.iterate n⟩ p
      (map f x g))).trans ((transport_trans (p.map (f.continuous.iterate n)) q _).symm.trans ?_))
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    rfl

/-- The free loops of a path-connected space grow as the conjugacy classes of the fundamental group
under the induced endomorphism. -/
theorem loopGrowthLE_iff [PathConnectedSpace X] {f : C(X, X)} {r : ℝ} {x : X} (p : Path (f x) x) :
    LoopGrowthLE f r ↔ ConjugacyGrowthLE (inducedEnd f p) r := by
  constructor
  · rintro ⟨x₀, S, hS, hS', h⟩
    let u := PathConnectedSpace.somePath x₀ x
    let e := fundamentalGroupMulEquivOfPath u
    refine ⟨e '' S, hS.image e, closure_image_eq_top e hS', fun g => ?_⟩
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep g
    obtain ⟨C, hC⟩ := h x γ
    refine ⟨C, fun n => ?_⟩
    obtain ⟨p', m, hm, hm'⟩ := hC n
    obtain ⟨q, hq⟩ := exists_iterate_inducedEnd f p n
    refine ⟨m, conjugacyLength_le_iff.2 ⟨_, ?_, wordLength_image_le e hm⟩, hm'⟩
    have h₁ : IsConj ((inducedEnd f p)^[n] (fromPath ⟦γ⟧)) (fundamentalGroupMulEquivOfPath q
        (fromPath ⟦γ.map (f.continuous.iterate n)⟧)) := by
      rw [hq]
      exact .refl _
    refine h₁.trans ((isConj_transport q (p'.trans u) _).trans ?_)
    rw [transport_trans]
  · rintro ⟨S, hS, hS', h⟩
    refine ⟨x, S, hS, hS', fun y γ => ?_⟩
    let u := PathConnectedSpace.somePath y x
    obtain ⟨C, hC⟩ := h (fundamentalGroupMulEquivOfPath u (.fromPath ⟦γ⟧))
    refine ⟨C, fun n => ?_⟩
    obtain ⟨m, hm, hm'⟩ := hC n
    obtain ⟨z, hz, hzm⟩ := conjugacyLength_le_iff.1 hm
    obtain ⟨q, hq⟩ := exists_iterate_inducedEnd f p n
    rw [hq, map_transport, ← transport_trans] at hz
    obtain ⟨p', rfl⟩ := exists_transport_eq _ _ hz
    exact ⟨p', m, hzm, hm'⟩

end Loop

end Published2
