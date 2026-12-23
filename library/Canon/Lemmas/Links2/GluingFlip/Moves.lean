import Canon.Lemmas.Links2.GluingFlip.Making
import Canon.Lemmas.Topology.TetrahedralGluing.Iso
import Canon.Published2.GluingIso.Relabel
import Canon.Published2.GluingMoves

/-!
# Bistellar flips and the four moves

A gluing of tetrahedra arises from another one by a bistellar flip exactly when it arises by one of
the 1–4, 2–3, 3–2 and 4–1 moves.

* `Published2.GluingFlip.Patch.map`: an isomorphism carries patches to patches.
* `Published2.GluingFlip.isBistellarMove_iff`: the flips are the four moves.
-/

namespace Published2.GluingFlip

open Equiv

universe u v

variable {τ : Type u} {σ : Type v} {F G : Finset (Fin 5)} {p : Facets τ F} {q : Facets σ G}
  {e : {t // t ∉ Set.range p.tetrahedron} ≃ {s // s ∉ Set.range q.tetrahedron}}
  {π : {t // t ∉ Set.range p.tetrahedron} → Perm (Fin 4)} {x : τ × Fin 4} {y y' : σ × Fin 4}
  {φ φ' : Perm (Fin 4)}

section Along

variable {i₀ : Fin 5} (n : Fin 4 ≃ {v : Fin 5 // v ≠ i₀})

/-- The names of the vertices of the facet `j` for which its common vertices with the facet `i₀`
have the same labels there. -/
def along (j : Fin 5) : Fin 4 ≃ {v : Fin 5 // v ≠ j} :=
  n.trans (slide i₀ j)

/-- The name of a vertex. -/
theorem along_apply (j : Fin 5) (c : Fin 4) : (along n j c : Fin 5) = swap i₀ j (n c) :=
  rfl

/-- The labels are kept from the facet `i₀` to the facet `j`. -/
theorem exchange_along (j : Fin 5) : exchange n (along n j) = 1 :=
  (eq_exchange fun _ => rfl).symm

/-- The labels are kept from the facet `j` to the facet `i₀`. -/
theorem exchange_along' (j : Fin 5) : exchange (along n j) n = 1 := by
  rw [← exchange_inv, exchange_along, inv_one]

/-- Two labels are exchanged between two other facets. -/
theorem exchange_along_along {k l : Fin 4} (h : k ≠ l) :
    exchange (along n (n k)) (along n (n l)) = swap k l := by
  have hne (c) : (n c : Fin 5) ≠ i₀ := (n c).2
  have hinj {c d} (h : c ≠ d) : (n c : Fin 5) ≠ n d := fun e => h (n.injective (Subtype.ext e))
  refine (eq_exchange fun c => ?_).symm
  rw [along_apply, along_apply]
  rcases eq_or_ne c k with rfl | hk
  · rw [swap_apply_left, swap_apply_right, swap_apply_right,
      swap_apply_of_ne_of_ne (hne c).symm (hne l).symm]
  rcases eq_or_ne c l with rfl | hl
  · rw [swap_apply_right, swap_apply_of_ne_of_ne (hne k) (hinj h),
      swap_apply_of_ne_of_ne (hne c) (hinj h.symm), swap_apply_right]
  · rw [swap_apply_of_ne_of_ne hk hl, swap_apply_of_ne_of_ne (hne c) (hinj hl),
      swap_apply_of_ne_of_ne (hne c) (hinj hk), swap_apply_of_ne_of_ne (hinj hk) (hinj hl)]

end Along

/-- The tetrahedra outside a patch that fills one part of the family. -/
theorem bijective_outside {κ A J : Type*} (f : J ↪ κ ⊕ A) (hf : Set.range f = Set.range .inr) :
    Function.Bijective fun k : κ => (⟨.inl k, by rw [hf]; simp⟩ : {t // t ∉ Set.range f}) := by
  refine ⟨fun k l h => Sum.inl_injective (congrArg Subtype.val h), fun ⟨t, ht⟩ => ?_⟩
  obtain k | a := t
  · exact ⟨k, rfl⟩
  · exact absurd (hf ▸ ⟨a, rfl⟩) ht

/-- The tetrahedra outside two such patches correspond. -/
theorem exists_outside {κ A B J J' : Type*} (f : J ↪ κ ⊕ A) (f' : J' ↪ κ ⊕ B)
    (hf : Set.range f = Set.range .inr) (hf' : Set.range f' = Set.range .inr) :
    ∃ e : {t // t ∉ Set.range f} ≃ {s // s ∉ Set.range f'},
      ∀ k h, (e ⟨.inl k, h⟩ : κ ⊕ B) = .inl k := by
  refine ⟨(ofBijective _ (bijective_outside f hf)).symm.trans
    (ofBijective _ (bijective_outside f' hf')), fun k h => ?_⟩
  have : (ofBijective _ (bijective_outside f hf)).symm ⟨.inl k, h⟩ = k :=
    (ofBijective _ (bijective_outside f hf)).symm_apply_apply k
  simp [this]

section Starring

variable {κ : Type u} {K : TetrahedralGluing (κ ⊕ Unit)} {p : Patch K F} {i₀ : F}

/-- The flip of a single tetrahedron is the 1–4 move. -/
theorem exists_isStarring (hF : ∀ i, i = i₀) (h₀ : p.tetrahedron i₀ = .inr ()) (hFG : IsCompl F G) :
    ∃ (L : TetrahedralGluing (κ ⊕ Fin 4)) (q : Patch L G),
      GluingMoves.IsStarring K L ∧ IsFlip p q := by
  have hne (j : G) : (j : Fin 5) ≠ i₀ :=
    fun h => Finset.disjoint_left.1 hFG.disjoint i₀.2 (h ▸ j.2)
  have hmem (c : Fin 4) : (p.name i₀ c : Fin 5) ∈ G := by
    rw [← hFG.compl_eq, Finset.mem_compl]
    exact fun h => (p.name i₀ c).2 (congrArg Subtype.val (hF ⟨_, h⟩))
  let q : Facets (κ ⊕ Fin 4) G :=
    ⟨⟨fun j => .inr ((p.name i₀).symm ⟨j, hne j⟩), fun j j' h => Subtype.ext <| congrArg
      (Subtype.val (p := (· ≠ (i₀ : Fin 5)))) ((p.name i₀).symm.injective (Sum.inr_injective h))⟩,
      fun j => along (p.name i₀) j⟩
  have hq (c : Fin 4) : q.tetrahedron ⟨_, hmem c⟩ = .inr c :=
    congrArg Sum.inr ((p.name i₀).symm_apply_apply c)
  obtain ⟨e, he⟩ := exists_outside p.tetrahedron q.tetrahedron
    (Set.ext fun t => ⟨fun ⟨i, hi⟩ => ⟨(), hi ▸ hF i ▸ h₀.symm⟩, fun ⟨_, ht⟩ => ⟨i₀, h₀.trans ht⟩⟩)
    (Set.ext fun t => ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨c, hc⟩ => ⟨_, (hq c).trans hc⟩⟩)
  obtain ⟨L, q', hq', hflip, hL⟩ := p.exists_isFlip ⟨_, i₀.2⟩ ⟨_, hmem 0⟩ hFG q e 1
  have ht : q'.tetrahedron = q.tetrahedron := congrArg Facets.tetrahedron hq'
  have hn : q'.name = q.name := congrArg Facets.name hq'
  refine ⟨L, q', ⟨fun k l hkl => ?_, fun f => ?_⟩, hflip⟩
  · have h := Patch.partner_eq (p := q') (i := ⟨_, hmem k⟩) (j := ⟨_, hmem l⟩) (a := l) <| by
      rw [hn]
      exact swap_apply_of_ne_of_ne ((p.name i₀ l).2) fun h =>
        hkl ((p.name i₀).injective (Subtype.ext h)).symm
    rw [ht, hn, hq, hq] at h
    have h' : exchange (q.name ⟨_, hmem k⟩) (q.name ⟨_, hmem l⟩) = swap k l :=
      exchange_along_along _ hkl
    rwa [h', swap_apply_right] at h
  · have key (f : (κ ⊕ Unit) × Fin 4) :
        Replaces p.toFacets q e 1 f (GluingMoves.outerFace f) 1 := by
      obtain ⟨k | _, a⟩ := f
      · have h := Replaces.outside (p := p.toFacets) (e := e) (π := 1) ⟨.inl k, ?_⟩ a
        · rwa [he] at h
        · rintro ⟨i, hi⟩
          rw [hF i, h₀] at hi
          exact Sum.inr_ne_inl hi
      · have h := Replaces.border (p := p.toFacets) (e := e) (π := 1) i₀ ⟨_, hmem a⟩ a 1 rfl
          fun c => rfl
        rwa [hq, h₀] at h
    simpa using hL _ _ _ _ _ (key f) (key _)

end Starring

section TwoThree

variable {κ : Type u} {K : TetrahedralGluing (κ ⊕ Fin 2)} {p : Patch K F} {i₀ i₁ : F}

/-- The flip of two tetrahedra with a common face is the 2–3 move. -/
theorem exists_isMove23 (h1 : K.partner (.inr 0, 3) = (.inr 1, 3))
    (h2 : K.vertexMap (.inr 0, 3) = 1) (hF : ∀ i, i = i₀ ∨ i = i₁) (h₀ : p.tetrahedron i₀ = .inr 0)
    (h₁ : p.tetrahedron i₁ = .inr 1) (h3 : (p.name i₀ 3 : Fin 5) = i₁) (hFG : IsCompl F G) :
    ∃ (L : TetrahedralGluing (κ ⊕ Fin 3)) (q : Patch L G), K.IsMove23 L ∧ IsFlip p q := by
  have hne (j : G) : (j : Fin 5) ≠ i₀ :=
    fun h => Finset.disjoint_left.1 hFG.disjoint i₀.2 (h ▸ j.2)
  have hne' (j : G) : (p.name i₀).symm ⟨j, hne j⟩ ≠ Fin.last 3 := fun h => by
    have h' : (p.name i₀ 3 : Fin 5) = j := by
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, ← h, apply_symm_apply]
    exact Finset.disjoint_left.1 hFG.disjoint i₁.2 (h3.symm.trans h' ▸ j.2)
  have hinj {c d : Fin 4} (h : c ≠ d) : (p.name i₀ c : Fin 5) ≠ p.name i₀ d :=
    fun e => h ((p.name i₀).injective (Subtype.ext e))
  have hmem (k : Fin 3) : (p.name i₀ k.castSucc : Fin 5) ∈ G := by
    rw [← hFG.compl_eq, Finset.mem_compl]
    intro h
    rcases hF ⟨_, h⟩ with h | h
    · exact (p.name i₀ k.castSucc).2 (congrArg Subtype.val h)
    · exact hinj k.castSucc_lt_last.ne ((congrArg Subtype.val h).trans h3.symm)
  let q : Facets (κ ⊕ Fin 3) G :=
    ⟨⟨fun j => .inr (((p.name i₀).symm ⟨j, hne j⟩).castPred (hne' j)), fun j j' h => Subtype.ext <|
      congrArg (Subtype.val (p := (· ≠ (i₀ : Fin 5)))) ((p.name i₀).symm.injective
        (Fin.castPred_inj.1 (Sum.inr_injective h)))⟩, fun j => along (p.name i₀) j⟩
  have hq (k : Fin 3) : q.tetrahedron ⟨_, hmem k⟩ = .inr k :=
    congrArg Sum.inr (Fin.castSucc_injective _ (by simp))
  obtain ⟨e, he⟩ := exists_outside p.tetrahedron q.tetrahedron
    (Set.ext fun t => ⟨fun ⟨i, hi⟩ => hi ▸ (hF i).elim (fun h => ⟨0, h ▸ h₀.symm⟩)
      fun h => ⟨1, h ▸ h₁.symm⟩, fun ⟨a, ha⟩ => ha ▸ by
        fin_cases a
        exacts [⟨i₀, h₀⟩, ⟨i₁, h₁⟩]⟩)
    (Set.ext fun t => ⟨fun ⟨j, hj⟩ => ⟨_, hj⟩, fun ⟨c, hc⟩ => ⟨_, (hq c).trans hc⟩⟩)
  obtain ⟨L, q', hq', hflip, hL⟩ := p.exists_isFlip ⟨_, i₀.2⟩ ⟨_, hmem 0⟩ hFG q e 1
  have ht : q'.tetrahedron = q.tetrahedron := congrArg Facets.tetrahedron hq'
  have hn : q'.name = q.name := congrArg Facets.name hq'
  refine ⟨L, q', ⟨h1, h2, fun k l hkl => ?_, fun f hf => ?_⟩, hflip⟩
  · have h := Patch.partner_eq (p := q') (i := ⟨_, hmem k⟩) (j := ⟨_, hmem l⟩)
        (a := l.castSucc) <| by
      rw [hn]
      exact swap_apply_of_ne_of_ne (p.name i₀ l.castSucc).2
        (hinj ((Fin.castSucc_injective _).ne hkl.symm))
    rw [ht, hn, hq, hq] at h
    have h' : exchange (q.name ⟨_, hmem k⟩) (q.name ⟨_, hmem l⟩) = swap k.castSucc l.castSucc :=
      exchange_along_along _ ((Fin.castSucc_injective _).ne hkl)
    rwa [h', swap_apply_right] at h
  · have hp : p.toFacets.name i₁ = along (p.name i₀) i₁ := by
      have h := (Patch.partner_eq (p := p) h3).2
      rw [h₀, h2] at h
      refine Equiv.ext fun c => Subtype.ext ?_
      have h' := name_exchange (p.name i₀) (p.name i₁) c
      rwa [← h] at h'
    have key (f : (κ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :
        Replaces p.toFacets q e 1 f (TetrahedralGluing.move23Face f).1
          (TetrahedralGluing.move23Face f).2 := by
      obtain ⟨k | i, a⟩ := f
      · have h := Replaces.outside (p := p.toFacets) (e := e) (π := 1) ⟨.inl k, ?_⟩ a
        · rwa [he] at h
        · rintro ⟨i, hi⟩
          rcases hF i with rfl | rfl
          · exact Sum.inr_ne_inl (h₀.symm.trans hi)
          · exact Sum.inr_ne_inl (h₁.symm.trans hi)
      · obtain ⟨l, rfl⟩ : ∃ l : Fin 3, l.castSucc = a := ⟨a.castPred (hf rfl), by simp⟩
        have hl : (⟨(l : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = l :=
          Fin.ext (Nat.mod_eq_of_lt l.2)
        have h3l : (3 : Fin 4) ≠ l.castSucc := l.castSucc_lt_last.ne'
        rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
        · have h := Replaces.border (p := p.toFacets) (e := e) (π := 1) i₀ ⟨_, hmem l⟩ l.castSucc
            1 rfl fun c => rfl
          rw [hq, h₀] at h
          simpa [TetrahedralGluing.move23Face, hl] using h
        · have h := Replaces.border (p := p.toFacets) (e := e) (π := 1) i₁ ⟨_, hmem l⟩ l.castSucc
            (swap l.castSucc 3) (by
              rw [hp]
              exact swap_apply_of_ne_of_ne (p.name i₀ _).2 (h3 ▸ hinj h3l.symm)) fun c => by
              have h' := name_exchange (along (p.name i₀) (p.name i₀ 3))
                (along (p.name i₀) (p.name i₀ l.castSucc)) c
              rw [exchange_along_along _ h3l, swap_comm, h3] at h'
              rwa [hp]
          rw [hq, h₁] at h
          simpa [TetrahedralGluing.move23Face, hl] using h
    refine hL _ _ _ _ _ (key f hf) (key _ fun h h' => ?_)
    have h4 : K.partner (.inr 1, 3) = (.inr 0, 3) := by rw [← h1, K.partner_partner]
    obtain ⟨i, hi⟩ := Sum.isRight_iff.1 h
    have hf' : f = K.partner (.inr i, 3) := by
      rw [← K.partner_partner f]
      exact congrArg K.partner (Prod.ext hi h')
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · rw [h1] at hf'
      exact hf (hf' ▸ rfl) (hf' ▸ rfl)
    · rw [h4] at hf'
      exact hf (hf' ▸ rfl) (hf' ▸ rfl)

end TwoThree

/-! ### Isomorphic gluings -/

section Map

variable {σ' : Type*} {g : TetrahedralGluing τ} {L : TetrahedralGluing σ}
  {L' : TetrahedralGluing σ'}
  (E : σ ≃ σ') (P : σ → Perm (Fin 4))
  (hE : ∀ f : σ × Fin 4, L'.partner (E f.1, P f.1 f.2) =
      (E (L.partner f).1, P (L.partner f).1 (L.partner f).2) ∧
    L'.vertexMap (E f.1, P f.1 f.2) = P (L.partner f).1 * L.vertexMap f * (P f.1)⁻¹)

/-- An isomorphism of gluings carries patches to patches. -/
def Patch.map (q : Patch L G) : Patch L' G where
  tetrahedron := q.tetrahedron.trans E.toEmbedding
  name i := (P (q.tetrahedron i)).symm.trans (q.name i)
  glued i j a ha := by
    obtain ⟨a, rfl⟩ := (P (q.tetrahedron i)).surjective a
    have ha' : (q.name i a : Fin 5) = j := by simpa using ha
    obtain ⟨h1, h2⟩ := hE (q.tetrahedron i, a)
    rw [(Patch.partner_eq ha').1] at h1 h2
    refine ⟨congrArg Prod.fst h1, fun c => ?_⟩
    obtain ⟨c, rfl⟩ := (P (q.tetrahedron i)).surjective c
    have h3 : L'.vertexMap ((q.tetrahedron.trans E.toEmbedding) i, P (q.tetrahedron i) a) = _ := h2
    rw [h3, (Patch.partner_eq ha').2]
    simp [name_exchange]

/-- A flip stays one when the new gluing is replaced by an isomorphic one. -/
theorem IsFlip.map {p : Patch g F} {q : Patch L G} (h : IsFlip p q) :
    IsFlip p (Patch.map E P hE q) := by
  obtain ⟨hF, hG, hFG, e, π, h⟩ := isFlip_iff.1 h
  have hr (s) : s ∉ Set.range q.tetrahedron ↔
      E s ∉ Set.range (Patch.map E P hE q).tetrahedron :=
    not_congr ⟨fun ⟨j, hj⟩ => ⟨j, congrArg E hj⟩, fun ⟨j, hj⟩ => ⟨j, E.injective hj⟩⟩
  have key {x y' φ'} (hx : Replaces p.toFacets (Patch.map E P hE q).toFacets
      (e.trans (E.subtypeEquiv hr)) (fun t => P (e t) * π t) x y' φ') :
      ∃ y φ, Replaces p.toFacets q.toFacets e π x y φ ∧ y' = (E y.1, P y.1 y.2) ∧
        φ' = P y.1 * φ := by
    cases hx with
    | outside t a => exact ⟨_, _, .outside t a, rfl, rfl⟩
    | border i j a φ ha hφ =>
      refine ⟨_, _, .border i j a ((P (q.tetrahedron j))⁻¹ * φ') ha hφ, ?_, ?_⟩
      · simp [Patch.map]
      · simp
  refine isFlip_iff.2 ⟨hF, hG, hFG, e.trans (E.subtypeEquiv hr), fun t => P (e t) * π t,
    fun x y φ y' φ' hx hy => ?_⟩
  obtain ⟨y, φ, hx', rfl, rfl⟩ := key hx
  obtain ⟨y', φ', hy', rfl, rfl⟩ := key hy
  obtain ⟨h1, h2⟩ := h _ _ _ _ _ hx' hy'
  rw [(hE y).1, (hE y).2, h1, h2]
  exact ⟨rfl, by group⟩

end Map

section Standard

variable {g : TetrahedralGluing τ}

/-- A relabelled gluing is isomorphic to the old one by the relabelling. -/
theorem relabel_apply {σ' : Type*} (L : TetrahedralGluing σ) (E : σ ≃ σ') (P : σ → Perm (Fin 4))
    (f : σ × Fin 4) :
    (GluingIso.relabel L E P).partner (E f.1, P f.1 f.2) =
        (E (L.partner f).1, P (L.partner f).1 (L.partner f).2) ∧
      (GluingIso.relabel L E P).vertexMap (E f.1, P f.1 f.2) =
        P (L.partner f).1 * L.vertexMap f * (P f.1)⁻¹ := by
  simp [GluingIso.relabel]

/-- A patch can be brought into a standard position: the tetrahedra of the patch are a part `A` of
the family, and their vertices have given names. -/
theorem Patch.exists_standard {A : Type*} (p : Patch g F) (α : F ≃ A)
    (N : (i : F) → Fin 4 ≃ {v : Fin 5 // v ≠ i}) :
    ∃ (K : TetrahedralGluing ({t // t ∉ Set.range p.tetrahedron} ⊕ A)) (p' : Patch K F),
      g.IsIso K ∧ (∀ i, p'.tetrahedron i = .inr (α i)) ∧ p'.name = N ∧
        ∀ {σ : Type v} {L : TetrahedralGluing σ} {G : Finset (Fin 5)} {q : Patch L G},
          IsFlip p q → IsFlip p' q := by
  let f : F ↪ {t // t ∉ Set.range p.tetrahedron} ⊕ A :=
    α.toEmbedding.trans ⟨.inr, Sum.inr_injective⟩
  have hf : Set.range f = Set.range .inr :=
    Set.ext fun t => ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨a, ha⟩ => ⟨α.symm a, by simp [f, ha]⟩⟩
  obtain ⟨E, hE, -⟩ := exists_equiv p.tetrahedron f (ofBijective _ (bijective_outside f hf))
  obtain ⟨P, hP, -⟩ := exists_fun p.tetrahedron (fun i => (p.name i).trans (N i).symm) 1
  refine ⟨GluingIso.relabel g E P, Patch.map E P (relabel_apply g E P) p,
    ⟨E, P, relabel_apply g E P⟩, hE, funext fun i => ?_, fun h =>
      IsFlip.symm (IsFlip.map E P _ (IsFlip.symm h))⟩
  change (P (p.tetrahedron i)).symm.trans (p.name i) = N i
  rw [hP]
  ext c
  simp

end Standard

/-- The facet `i` keeps its names. -/
theorem along_self {i : Fin 5} (n : Fin 4 ≃ {v : Fin 5 // v ≠ i}) : along n i = n :=
  Equiv.ext fun c => Subtype.ext (by rw [along_apply, swap_self, refl_apply])

section Moves

variable {τ σ : Type u} {K : TetrahedralGluing τ} {L : TetrahedralGluing σ}

/-- A flip of one tetrahedron is a 1–4 move. -/
theorem isOneFourMove_of_isFlip {p : Patch K F} {q : Patch L G} (h : IsFlip p q) (hF : F.card = 1) :
    GluingMoves.IsOneFourMove K L := by
  let α : F ≃ Unit := (F.equivFinOfCardEq hF).trans (ofUnique (Fin 1) Unit)
  obtain ⟨K₀, p₀, hK, hp₀, -, h₀⟩ := Patch.exists_standard p α p.name
  obtain ⟨L₀, q₀, hs, hq₀⟩ := exists_isStarring (p := p₀) (i₀ := α.symm ())
    (fun i => α.injective rfl) (hp₀ _) h.2.2.1
  exact ⟨_, K₀, L₀, hs, hK, IsFlip.isIso (h₀ h) hq₀⟩

/-- A flip of two tetrahedra is a 2–3 move. -/
theorem isTwoThreeMove_of_isFlip {p : Patch K F} {q : Patch L G} (h : IsFlip p q)
    (hF : F.card = 2) : K.IsTwoThreeMove L := by
  let α : F ≃ Fin 2 := F.equivFinOfCardEq hF
  have hne : (α.symm 1 : Fin 5) ≠ α.symm 0 :=
    fun h => one_ne_zero (α.symm.injective (Subtype.ext h))
  let n : Fin 4 ≃ {v : Fin 5 // v ≠ α.symm 0} :=
    (swap ((p.name (α.symm 0)).symm ⟨α.symm 1, hne⟩) 3).trans (p.name (α.symm 0))
  obtain ⟨K₀, p₀, hK, hp₀, hn, h₀⟩ := Patch.exists_standard p α fun i => along n i
  have h3 : (p₀.name (α.symm 0) 3 : Fin 5) = α.symm 1 := by
    rw [hn]
    simp [along_self, n]
  have h4 := Patch.partner_eq h3
  have h5 : exchange (p₀.name (α.symm 0)) (p₀.name (α.symm 1)) = 1 := by
    rw [hn]
    dsimp only
    rw [along_self, exchange_along]
  rw [hp₀, hp₀, h5, apply_symm_apply, apply_symm_apply] at h4
  have hi (i : F) : i = α.symm 0 ∨ i = α.symm 1 := by
    rw [eq_symm_apply, eq_symm_apply]
    exact (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) _
  obtain ⟨L₀, q₀, hs, hq₀⟩ :=
    exists_isMove23 h4.1 h4.2 hi (by simp [hp₀]) (by simp [hp₀]) h3 h.2.2.1
  exact ⟨_, K₀, L₀, hs, hK, IsFlip.isIso (h₀ h) hq₀⟩

/-- Every tetrahedron is a patch of one facet. -/
theorem exists_patch_single (K : TetrahedralGluing τ) (t : τ) :
    ∃ p : Patch K {4}, ∀ i, p.tetrahedron i = t :=
  ⟨⟨⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩,
    fun i => along (finSuccAboveEquiv (4 : Fin 5)) i, fun i j a ha => by
      obtain rfl := Subsingleton.elim i j
      exact absurd ha (along _ (i : Fin 5) a).2⟩, fun _ => rfl⟩

/-- Two different tetrahedra with a common face form a patch of two facets. -/
theorem exists_patch_pair {t₀ t₁ : τ} {a : Fin 4} (h : t₀ ≠ t₁) (ha : (K.partner (t₀, a)).1 = t₁) :
    ∃ p : Patch K {3, 4}, p.tetrahedron ⟨4, by simp⟩ = t₀ ∧ p.tetrahedron ⟨3, by simp⟩ = t₁ ∧
      (p.name ⟨4, by simp⟩ a : Fin 5) = 3 := by
  let n : Fin 4 ≃ {v : Fin 5 // v ≠ 4} := (swap a 3).trans (finSuccAboveEquiv 4)
  have hn : n a = ⟨3, by decide⟩ := by
    simp only [n, trans_apply, swap_apply_left]
    rfl
  let φ := K.vertexMap (t₀, a)
  have hi (i : ({3, 4} : Finset (Fin 5))) : i = ⟨4, by simp⟩ ∨ i = ⟨3, by simp⟩ := by
    revert i
    decide
  obtain ⟨f, h₄, h₃, n₄, n₃⟩ : ∃ f : Facets τ {3, 4}, f.tetrahedron ⟨4, by simp⟩ = t₀ ∧
      f.tetrahedron ⟨3, by simp⟩ = t₁ ∧ f.name ⟨4, by simp⟩ = n ∧
        f.name ⟨3, by simp⟩ = φ.symm.trans (along n 3) := by
    refine ⟨⟨⟨fun i => if (i : Fin 5) = 4 then t₀ else t₁, fun i j hij => ?_⟩,
      fun i => (if (i : Fin 5) = 4 then 1 else φ.symm : Perm (Fin 4)).trans (along n i)⟩, rfl, rfl,
        along_self n, rfl⟩
    rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
    exacts [rfl, absurd hij h, absurd hij h.symm, rfl]
  refine ⟨⟨f.tetrahedron, f.name, fun i j b hb => ?_⟩, h₄, h₃, by simp only [n₄, hn]⟩
  rcases eq_or_ne i j with rfl | hij
  · exact absurd hb (f.name i b).2
  rcases hi i with rfl | rfl <;> rcases hi j with rfl | rfl
  · exact absurd rfl hij
  · obtain rfl : b = a := n.injective (Subtype.ext (by rw [n₄] at hb; rw [hb, hn]))
    rw [h₄, h₃, n₄, n₃]
    exact ⟨ha, fun c => by simp [φ, along_apply]⟩
  · rw [n₃] at hb
    obtain ⟨b, rfl⟩ := φ.surjective b
    have hb' : swap 4 3 (n b : Fin 5) = 4 := by simpa [along_apply] using hb
    rw [swap_apply_eq_iff, swap_apply_left] at hb'
    obtain rfl : b = a := n.injective (Subtype.ext (by rw [hb', hn]))
    have hp : (t₁, φ b) = K.partner (t₀, b) := Prod.ext ha.symm (K.vertexMap_self _)
    rw [h₃, h₄, n₃, n₄, hp, K.partner_partner, K.vertexMap_partner]
    refine ⟨rfl, fun c => ?_⟩
    change _ = swap 3 4 (swap 4 3 (n (φ.symm c) : Fin 5))
    rw [swap_comm, swap_apply_self]
    rfl
  · exact absurd rfl hij

/-- Two gluings with the same pairing and the same vertex maps are one gluing. -/
theorem gluing_ext {K L : TetrahedralGluing τ}
    (h : ∀ f, K.partner f = L.partner f ∧ K.vertexMap f = L.vertexMap f) : K = L := by
  cases K; cases L
  obtain rfl := funext fun f => (h f).1
  obtain rfl := funext fun f => (h f).2
  rfl

/-- The gluing after a 1–4 move at a given tetrahedron is determined. -/
theorem eq_of_isStarring {K : TetrahedralGluing (τ ⊕ Unit)} {L L' : TetrahedralGluing (τ ⊕ Fin 4)}
    (h : GluingMoves.IsStarring K L) (h' : GluingMoves.IsStarring K L') : L = L' := by
  refine gluing_ext fun f => ?_
  have outer (f : (τ ⊕ Unit) × Fin 4) := And.intro ((h.2 f).1.trans (h'.2 f).1.symm)
    ((h.2 f).2.trans (h'.2 f).2.symm)
  obtain ⟨t | k, l⟩ := f
  · exact outer (.inl t, l)
  rcases eq_or_ne k l with rfl | hkl
  · exact outer (.inr (), k)
  · exact ⟨(h.1 k l hkl).1.trans (h'.1 k l hkl).1.symm, (h.1 k l hkl).2.trans (h'.1 k l hkl).2.symm⟩

/-- The gluing after a 2–3 move at two given tetrahedra is determined. -/
theorem eq_of_isMove23 {K : TetrahedralGluing (τ ⊕ Fin 2)} {L L' : TetrahedralGluing (τ ⊕ Fin 3)}
    (h : K.IsMove23 L) (h' : K.IsMove23 L') : L = L' := by
  refine gluing_ext fun f => ?_
  have outer (f : (τ ⊕ Fin 2) × Fin 4) (hf : f.1.isRight → f.2 ≠ 3) :=
    And.intro ((h.2.2.2 f hf).1.trans (h'.2.2.2 f hf).1.symm)
      ((h.2.2.2 f hf).2.trans (h'.2.2.2 f hf).2.symm)
  obtain ⟨t | k, a⟩ := f
  · exact outer (.inl t, a) nofun
  have hk : (⟨(k : ℕ) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = k :=
    Fin.ext (Nat.mod_eq_of_lt k.2)
  rcases eq_or_ne a (Fin.last 3) with rfl | ha
  · simpa [TetrahedralGluing.move23Face, hk] using
      outer (.inr 1, k.castSucc) fun _ => k.castSucc_lt_last.ne
  obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 ha
  rcases eq_or_ne k l with rfl | hkl
  · simpa [TetrahedralGluing.move23Face, hk] using
      outer (.inr 0, k.castSucc) fun _ => k.castSucc_lt_last.ne
  · exact ⟨(h.2.2.1 k l hkl).1.trans (h'.2.2.1 k l hkl).1.symm,
      (h.2.2.1 k l hkl).2.trans (h'.2.2.1 k l hkl).2.symm⟩

/-- Isomorphic gluings have flips at once. -/
theorem exists_isFlip_of_isIso {τ' σ' : Type u} {K' : TetrahedralGluing τ'}
    {L' : TetrahedralGluing σ'} (hK : K.IsIso K') (hL : L.IsIso L') {p : Patch K F} {q : Patch L G}
    (h : IsFlip p q) : ∃ (p : Patch K' F) (q : Patch L' G), IsFlip p q := by
  obtain ⟨E, P, hE⟩ := hK
  obtain ⟨E', P', hE'⟩ := hL
  exact ⟨_, _, IsFlip.symm (IsFlip.map E P hE (IsFlip.symm (IsFlip.map E' P' hE' h)))⟩

/-- Every 1–4 move is a flip. -/
theorem exists_isFlip_of_isOneFourMove (h : GluingMoves.IsOneFourMove K L) :
    ∃ (p : Patch K {4}) (q : Patch L {0, 1, 2, 3}), IsFlip p q := by
  obtain ⟨κ, K₀, L₀, h, hK, hL⟩ := h
  obtain ⟨p, hp⟩ := exists_patch_single K₀ (.inr ())
  obtain ⟨L₁, q, h₁, hq⟩ := exists_isStarring (p := p) (i₀ := ⟨4, by simp⟩) (G := {0, 1, 2, 3})
    (fun i => Subsingleton.elim _ _) (hp _) (by decide)
  obtain rfl := eq_of_isStarring h h₁
  exact exists_isFlip_of_isIso hK.symm hL.symm hq

/-- Every 2–3 move is a flip. -/
theorem exists_isFlip_of_isTwoThreeMove (h : K.IsTwoThreeMove L) :
    ∃ (p : Patch K {3, 4}) (q : Patch L {0, 1, 2}), IsFlip p q := by
  obtain ⟨κ, K₀, L₀, h, hK, hL⟩ := h
  obtain ⟨p, h₀, h₁, hp⟩ := exists_patch_pair (K := K₀) (t₀ := .inr 0) (t₁ := .inr 1) (a := 3)
    (by simp) (by rw [h.1])
  obtain ⟨L₁, q, h', hq⟩ := exists_isMove23 (p := p) (G := {0, 1, 2}) h.1 h.2.1 (by decide) h₀ h₁ hp
    (by decide)
  obtain rfl := eq_of_isMove23 h h'
  exact exists_isFlip_of_isIso hK.symm hL.symm hq

/-- **The flips are the four moves**: the 1–4, 2–3, 3–2 and 4–1 moves. -/
theorem isBistellarMove_iff : GluingMoves.IsBistellarMove K L ↔
    ∃ (F G : Finset (Fin 5)) (p : Patch K F) (q : Patch L G), IsFlip p q := by
  constructor
  · rintro (h | h | h | h)
    · obtain ⟨p, q, h⟩ := exists_isFlip_of_isOneFourMove h
      exact ⟨_, _, p, q, h⟩
    · obtain ⟨p, q, h⟩ := exists_isFlip_of_isOneFourMove h
      exact ⟨_, _, q, p, IsFlip.symm h⟩
    · obtain ⟨p, q, h⟩ := exists_isFlip_of_isTwoThreeMove h
      exact ⟨_, _, p, q, h⟩
    · obtain ⟨p, q, h⟩ := exists_isFlip_of_isTwoThreeMove h
      exact ⟨_, _, q, p, IsFlip.symm h⟩
  · rintro ⟨F, G, p, q, h⟩
    have h1 := h.1.card_pos
    have h2 := h.2.1.card_pos
    have h3 : F.card + G.card = 5 := by
      rw [← h.2.2.1.compl_eq, Finset.card_add_card_compl, Fintype.card_fin]
    obtain h | h | h | h : F.card = 1 ∨ F.card = 2 ∨ G.card = 2 ∨ G.card = 1 := by omega
    · exact .inl (isOneFourMove_of_isFlip ‹_› h)
    · exact .inr (.inr (.inl (isTwoThreeMove_of_isFlip ‹_› h)))
    · exact .inr (.inr (.inr (isTwoThreeMove_of_isFlip (IsFlip.symm ‹_›) h)))
    · exact .inr (.inl (isOneFourMove_of_isFlip (IsFlip.symm ‹_›) h))

end Moves

end Published2.GluingFlip
