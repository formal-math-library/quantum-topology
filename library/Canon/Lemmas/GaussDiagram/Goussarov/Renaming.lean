import Canon.Lemmas.GaussDiagram.Goussarov.Finger

/-!
# Renaming the arrows and chords of a word

A permutation of the names carries a long Gauss diagram with chords to the same diagram.  All
operations on words commute with it.

## Main definitions

* `GaussWord.rename`: the action of a permutation of names on a point.
* `GaussWord.Renamed`: two words differ by a permutation of the names.
* `GaussWord.skel`: the chord diagram of a word.
-/

namespace GaussWord

/-- The point with its name replaced. -/
def rename (σ : Equiv.Perm ℕ) (p : Pt) : Pt := ⟨σ p.name, p.kind, p.sign⟩

/-- The word `u'` is the word `u` with the names permuted. -/
def Renamed (u u' : List Pt) : Prop := ∃ σ : Equiv.Perm ℕ, u' = u.map (rename σ)

/-- The chord diagram of a word: the ends of chords in their order. -/
def skel (w : List Pt) : List Pt := w.filter fun p => p.kind.isNone

variable {σ : Equiv.Perm ℕ}

/-- Renaming back restores the word. -/
theorem map_rename_map_symm (σ : Equiv.Perm ℕ) (w : List Pt) :
    (w.map (rename σ)).map (rename σ.symm) = w := by
  simp [rename, Function.comp_def]

/-- Renamings that agree on the names of a word act alike on it. -/
theorem map_rename_eq_of_eqOn {τ : Equiv.Perm ℕ} {w : List Pt}
    (h : ∀ a ∈ names w, σ a = τ a) : w.map (rename σ) = w.map (rename τ) :=
  List.map_congr_left fun p hp => by simp [rename, h _ (name_mem_names hp)]

/-- Being a renaming is symmetric. -/
theorem Renamed.symm {u u' : List Pt} (h : Renamed u u') : Renamed u' u := by
  obtain ⟨σ, rfl⟩ := h
  exact ⟨σ.symm, (map_rename_map_symm σ u).symm⟩

/-- Being a renaming is transitive. -/
theorem Renamed.trans {u u' u'' : List Pt} (h : Renamed u u') (h' : Renamed u' u'') :
    Renamed u u'' := by
  obtain ⟨σ, rfl⟩ := h
  obtain ⟨τ, rfl⟩ := h'
  exact ⟨σ.trans τ, by simp [rename, Function.comp_def]⟩

/-- An injection of a finite set of numbers is the restriction of a permutation. -/
theorem exists_perm_eqOn (s : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f s) :
    ∃ σ : Equiv.Perm ℕ, ∀ a ∈ s, σ a = f a := by
  induction s using Finset.induction with
  | empty => exact ⟨Equiv.refl ℕ, by simp⟩
  | insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih (hf.mono (by simp))
    refine ⟨σ.trans (Equiv.swap (σ a) (f a)), fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · simp
    · simp only [Equiv.trans_apply, hσ b hb]
      refine Equiv.swap_apply_of_ne_of_ne (fun e => ?_) fun e => ?_
      · exact ha (σ.injective (e.symm.trans (hσ b hb).symm) ▸ hb)
      · exact ha (hf (by simp [hb]) (by simp) e ▸ hb)

/-- The names of a renamed word. -/
theorem names_map_rename (w : List Pt) : names (w.map (rename σ)) = (names w).image σ := by
  ext a
  simp [mem_names, rename]

/-- The chords of a renamed word. -/
theorem chd_map_rename (w : List Pt) : chd (w.map (rename σ)) = (chd w).image σ := by
  ext a
  simp [mem_chd, rename, and_assoc]

/-- The arrows of a renamed word. -/
theorem arr_map_rename (w : List Pt) : arr (w.map (rename σ)) = (arr w).image σ := by
  ext a
  simp [mem_arr, rename, and_assoc]

/-- Deletion commutes with renaming. -/
theorem drop_map_rename (w : List Pt) (T : Finset ℕ) :
    drop (w.map (rename σ)) (T.image σ) = (drop w T).map (rename σ) := by
  simp [drop, List.filter_map, rename, Function.comp_def]

/-- The chord diagram commutes with renaming. -/
theorem skel_map_rename (w : List Pt) : skel (w.map (rename σ)) = (skel w).map (rename σ) := by
  simp [skel, List.filter_map, rename, Function.comp_def]

/-- Renaming keeps validity. -/
theorem IsValid.map_rename {w : List Pt} (hw : IsValid w) (σ : Equiv.Perm ℕ) :
    IsValid (w.map (rename σ)) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨u, v, h, hs, hk⟩ := hw p hp
  refine ⟨rename σ u, rename σ v, ?_, hs, hk⟩
  rw [List.filter_map]
  simp only [Function.comp_def, rename, EmbeddingLike.apply_eq_iff_eq, h]
  rfl

/-- Renaming keeps all arrows rightward. -/
theorem AllRight.map_rename {w : List Pt} (h : AllRight w) (σ : Equiv.Perm ℕ) :
    AllRight (w.map (rename σ)) := by
  intro pre x post e hk
  obtain ⟨A, B, rfl, rfl, hB⟩ := List.map_eq_append_iff.1 e
  obtain ⟨z, C, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hB
  rw [names_map_rename]
  exact Finset.mem_image_of_mem σ (h A z C rfl hk)

/-- Renaming keeps the first leftward arrow. -/
theorem FirstLeft.map_rename {w : List Pt} {x : Pt} (h : FirstLeft w x) (σ : Equiv.Perm ℕ) :
    FirstLeft (w.map (rename σ)) (rename σ x) := by
  obtain ⟨pre, post, rfl, hk, hn, hp⟩ := h
  refine ⟨pre.map (rename σ), post.map (rename σ), by simp, hk, ?_, hp.map_rename σ⟩
  rw [names_map_rename]
  simpa [rename] using hn

/-- Renaming keeps prohibited pairs. -/
theorem Pair.map_rename {w : List Pt} (h : Pair w) (σ : Equiv.Perm ℕ) :
    Pair (w.map (rename σ)) := by
  obtain ⟨pre, x, y, post, rfl, hx, hy, hn⟩ := h
  refine ⟨pre.map (rename σ), rename σ x, rename σ y, post.map (rename σ), by simp, hx, hy, ?_⟩
  rw [names_map_rename]
  simpa [rename] using hn

/-- A renamed word has a prohibited pair exactly if the word has. -/
theorem pair_map_rename_iff (w : List Pt) : Pair (w.map (rename σ)) ↔ Pair w :=
  ⟨fun h => map_rename_map_symm σ w ▸ h.map_rename σ.symm, fun h => h.map_rename σ⟩

/-- Renaming keeps the first prohibited pair. -/
theorem FirstPair.map_rename {w : List Pt} {pre post : List Pt} {x y : Pt}
    (h : FirstPair w (pre, x, y, post)) (σ : Equiv.Perm ℕ) :
    FirstPair (w.map (rename σ))
      (pre.map (rename σ), rename σ x, rename σ y, post.map (rename σ)) := by
  obtain ⟨e, hx, hy, hn, hp⟩ := h
  dsimp only at e hx hy hn hp
  refine ⟨by simp [e], hx, hy, ?_, ?_⟩
  · dsimp only
    rw [names_map_rename]
    simpa [rename] using hn
  · simpa using (pair_map_rename_iff (σ := σ) (pre ++ [x])).not.2 hp

/-- Turning round commutes with renaming. -/
theorem flip_map_rename (a : ℕ) (w : List Pt) :
    flip (σ a) (w.map (rename σ)) = (flip a w).map (rename σ) := by
  simp only [flip, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p.name = a <;> simp [flipPt, rename, h]

/-- Making a chord commutes with renaming. -/
theorem toChord_map_rename (a : ℕ) (w : List Pt) :
    toChord (σ a) (w.map (rename σ)) = (toChord a w).map (rename σ) := by
  simp only [toChord, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  by_cases h : p.name = a <;> simp [chordPt, rename, h]

/-- The slide at one point commutes with renaming. -/
theorem expand_rename (b₁ b₂ : ℕ) (x y p : Pt) :
    expand (σ b₁) (σ b₂) (rename σ x) (rename σ y) (rename σ p) =
      (expand b₁ b₂ x y p).map (rename σ) := by
  have h : fingerSign (rename σ x) (rename σ y) = fingerSign x y := rfl
  simp only [expand, h, show ∀ q, (rename σ q).name = σ q.name from fun _ => rfl,
    show ∀ q, (rename σ q).kind = q.kind from fun _ => rfl,
    show ∀ q, (rename σ q).sign = q.sign from fun _ => rfl, EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> simp [rename]

/-- The slide commutes with renaming. -/
theorem finger_map_rename (b₁ b₂ : ℕ) (pre post : List Pt) (x y : Pt) :
    finger (σ b₁) (σ b₂) (pre.map (rename σ), rename σ x, rename σ y, post.map (rename σ)) =
      (finger b₁ b₂ (pre, x, y, post)).map (rename σ) := by
  simp [finger, List.map_flatMap, List.flatMap_map, expand_rename]

/-- The slides with two choices of fresh names differ by a renaming. -/
theorem finger_renamed {w pre post : List Pt} {x y : Pt} (hw : w = pre ++ x :: y :: post)
    {b₁ b₂ c₁ c₂ : ℕ} (σ : Equiv.Perm ℕ) (h₁ : b₁ ∉ names w) (h₂ : b₂ ∉ names w) (hb : b₁ ≠ b₂)
    (h₁' : c₁ ∉ (names w).image σ) (h₂' : c₂ ∉ (names w).image σ) (hc : c₁ ≠ c₂) :
    Renamed (finger b₁ b₂ (pre, x, y, post))
      (finger c₁ c₂ (pre.map (rename σ), rename σ x, rename σ y, post.map (rename σ))) := by
  classical
  let f : ℕ → ℕ := fun a => if a = b₁ then c₁ else if a = b₂ then c₂ else σ a
  have hfσ : ∀ a ∈ names w, f a = σ a := fun a ha => by
    simp [f, show a ≠ b₁ from fun e => h₁ (e ▸ ha), show a ≠ b₂ from fun e => h₂ (e ▸ ha)]
  have hf : Set.InjOn f ↑(insert b₁ (insert b₂ (names w))) := by
    have hmem : ∀ a ∈ names w, σ a ≠ c₁ ∧ σ a ≠ c₂ := fun a ha =>
      ⟨fun e => h₁' (e ▸ Finset.mem_image_of_mem σ ha),
        fun e => h₂' (e ▸ Finset.mem_image_of_mem σ ha)⟩
    intro a ha a' ha' e
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha ha'
    have e₁ : f b₁ = c₁ := by simp [f]
    have e₂ : f b₂ = c₂ := by simp [f, hb.symm]
    rcases ha with rfl | rfl | ha <;> rcases ha' with rfl | rfl | ha' <;>
      try rfl
    · exact absurd (e₁.symm.trans (e.trans e₂)) hc
    · exact absurd (e₁.symm.trans (e.trans (hfσ a' ha'))) (hmem a' ha').1.symm
    · exact absurd (e₁.symm.trans (e.symm.trans e₂)) hc
    · exact absurd (e₂.symm.trans (e.trans (hfσ a' ha'))) (hmem a' ha').2.symm
    · exact absurd ((hfσ a ha).symm.trans (e.trans e₁)) (hmem a ha).1
    · exact absurd ((hfσ a ha).symm.trans (e.trans e₂)) (hmem a ha).2
    · exact σ.injective ((hfσ a ha).symm.trans (e.trans (hfσ a' ha')))
  obtain ⟨τ, hτ⟩ := exists_perm_eqOn _ f hf
  have hστ : ∀ a ∈ names w, σ a = τ a := fun a ha => by
    rw [hτ a (by simp [ha]), hfσ a ha]
  subst hw
  refine ⟨τ, ?_⟩
  have hb₁ : c₁ = τ b₁ := by rw [hτ b₁ (by simp)]; simp [f]
  have hb₂ : c₂ = τ b₂ := by rw [hτ b₂ (by simp)]; simp [f, hb.symm]
  have hsub : ∀ l : List Pt, (∀ p ∈ l, p ∈ pre ++ x :: y :: post) →
      l.map (rename σ) = l.map (rename τ) :=
    fun l hl => map_rename_eq_of_eqOn fun a ha => by
      obtain ⟨p, hp, rfl⟩ := mem_names.1 ha
      exact hστ _ (name_mem_names (hl p hp))
  have hpt : ∀ p ∈ pre ++ x :: y :: post, rename σ p = rename τ p := fun p hp => by
    simp [rename, hστ _ (name_mem_names hp)]
  rw [hb₁, hb₂, hsub pre (fun p hp => by simp [hp]), hsub post (fun p hp => by simp [hp]),
    hpt x (by simp), hpt y (by simp), finger_map_rename]

end GaussWord
