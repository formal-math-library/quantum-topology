import Canon.HigherFusion.Ribbon.OrientedTangle
import Canon.Lemmas.Tangle.Higher.StrictSegal

/-!
# Oriented framed tangles glue strictly

A restriction of a family of oriented framed tangles to selected intervals consists of exactly the
points of the family over the new box, with the old trivialisation.  Two families that agree over
the interval that they share in one direction are the parts of exactly one family with the
intervals of both: the strict Segal condition in each of the three directions.

## Main results

* `HigherFusion.OrientedTangSimplex.mem_reindex_iff`: the points of a restriction.
* `HigherFusion.OrientedTangSimplex.existsUnique_glue_direction`: gluing in one direction.
* `HigherFusion.existsUnique_orientedTang_slice_glue`: the strict Segal condition of the space of
  oriented framed tangles.
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion

section Intervals

variable {p q m l : ℕ}

/-- Intervals with the last of one family equal to the first of the other are the first and the
last intervals of one family. -/
theorem exists_intervals_append (hm : m = p + q) (I₁ : IntSimplex p l) (I₂ : IntSimplex q l)
    (ha : I₁.a (Fin.last p) = I₂.a 0) (hb : I₁.b (Fin.last p) = I₂.b 0)
    (g₁ : Fin (p + 1) →o Fin (m + 1)) (g₂ : Fin (q + 1) →o Fin (m + 1))
    (hg₁ : ∀ x, (g₁ x : ℕ) = x) (hg₂ : ∀ x, (g₂ x : ℕ) = x + p) :
    ∃ I : IntSimplex m l, I.reindex g₁ = I₁ ∧ I.reindex g₂ = I₂ := by
  subst hm
  exact ⟨I₁.concat I₂ ha hb, IntSimplex.reindex_concat_front _ _ ha hb g₁ hg₁,
    IntSimplex.reindex_concat_back _ _ ha hb g₂ hg₂⟩

/-- Two families of intervals with the same entries are selections of one family. -/
theorem exists_intervals_same {p₀ : ℕ} (hp : p = m) (hq : q = m) (h₀ : p₀ = m)
    (I₁ : IntSimplex p l) (I₂ : IntSimplex q l) (g₁ : Fin (p + 1) →o Fin (m + 1))
    (g₂ : Fin (q + 1) →o Fin (m + 1)) (c₁ : Fin (p₀ + 1) →o Fin (p + 1))
    (c₂ : Fin (p₀ + 1) →o Fin (q + 1)) (hg₁ : ∀ x, (g₁ x : ℕ) = x) (hg₂ : ∀ x, (g₂ x : ℕ) = x)
    (hc₁ : ∀ x, (c₁ x : ℕ) = x) (hc₂ : ∀ x, (c₂ x : ℕ) = x)
    (h : I₁.reindex c₁ = I₂.reindex c₂) :
    ∃ I : IntSimplex m l, I.reindex g₁ = I₁ ∧ I.reindex g₂ = I₂ := by
  subst hp hq h₀
  obtain rfl : g₁ = OrderHom.id := OrderHom.ext _ _ (funext fun x => Fin.ext (hg₁ x))
  obtain rfl : g₂ = OrderHom.id := OrderHom.ext _ _ (funext fun x => Fin.ext (hg₂ x))
  obtain rfl : c₁ = OrderHom.id := OrderHom.ext _ _ (funext fun x => Fin.ext (hc₁ x))
  obtain rfl : c₂ = OrderHom.id := OrderHom.ext _ _ (funext fun x => Fin.ext (hc₂ x))
  exact ⟨I₁, rfl, h⟩

end Intervals

namespace OrientedTangSimplex

variable {k k' k₀ k₁ k₂ : Fin 3 → ℕ} {l : ℕ}

/-- The points of a restriction are all the points of the family strictly between the outer ends
of the selected intervals, in every direction. -/
theorem mem_reindex_iff (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : OrientedTangSimplex k l) (x : Total 0 3 l) :
    x ∈ (σ.reindex g).M ↔ x ∈ σ.M ∧ ∀ i, (σ.I i).a (g i 0) x.2.2 < x.2.1 i ∧
      x.2.1 i < (σ.I i).b (g i (Fin.last _)) x.2.2 :=
  Iff.rfl

open scoped Classical in
/-- A family of curves, covered by two families of oriented framed tangles with the same
trivialisation on their overlap, has exactly the trivialisation of these. -/
theorem exists_glue (σ₀ : PBordSimplex 0 1 3 k l) (σ₁ : OrientedTangSimplex k₁ l)
    (σ₂ : OrientedTangSimplex k₂ l) (h₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I)
    (h₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I) (hcov : σ₀.M ⊆ σ₁.M ∪ σ₂.M)
    (hagree : ∀ x, x ∈ σ₁.M → x ∈ σ₂.M → σ₁.normal x = σ₂.normal x) :
    ∃ σ : OrientedTangSimplex k l, σ.toPBordSimplex = σ₀ ∧
      (∀ x ∈ σ₁.M, σ.normal x = σ₁.normal x) ∧ ∀ x ∈ σ₂.M, σ.normal x = σ₂.normal x := by
  let ν : Total 0 3 l → (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ) := fun x =>
    if x ∈ σ₁.M then σ₁.normal x else σ₂.normal x
  have hν₁ : ∀ x ∈ σ₁.M, ν x = σ₁.normal x := fun x hx => if_pos hx
  have hν₂ : ∀ x ∈ σ₂.M, ν x = σ₂.normal x := fun x hx => by
    by_cases hx₁ : x ∈ σ₁.M
    · exact (if_pos hx₁).trans (hagree x hx₁ hx)
    · exact if_neg hx₁
  -- near each of its points the family is the part that contains the point
  have hlocal : ∀ {j : Fin 3 → ℕ} (τ : OrientedTangSimplex j l),
      τ.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily τ.I → (∀ x ∈ τ.M, ν x = τ.normal x) → ∀ x ∈ τ.M,
      ContinuousWithinAt ν σ₀.M x ∧ ∀ v, ν x v = 0 ↔
        ((0, v, 0) : Ambient 0 3 l) ∈
          tangentSpace (Total.toAmbient '' σ₀.M) x.toAmbient := by
    intro j τ hτ hντ x hx
    refine ⟨?_, fun v => ?_⟩
    · rw [← continuousWithinAt_inter
        ((isOpen_preimage_boxFamily 0 τ.I).mem_nhds (τ.subset_box x hx)), ← hτ]
      exact (τ.continuousOn_normal x hx).congr hντ (hντ x hx)
    · obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 τ.I
      have e : Total.toAmbient '' τ.M = Total.toAmbient '' σ₀.M ∩ W := by
        rw [hτ]
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨⟨y, hy.1, rfl⟩, (hWI y).2 hy.2⟩
        · rintro ⟨⟨y, hy, rfl⟩, hyW⟩
          exact ⟨y, ⟨hy, (hWI y).1 hyW⟩, rfl⟩
      rw [hντ x hx, τ.normal_eq_zero_iff x hx, e,
        tangentSpace_inter_of_isOpen hW ((hWI x).2 (τ.subset_box x hx))]
  have hboth : ∀ x ∈ σ₀.M, ContinuousWithinAt ν σ₀.M x ∧ ∀ v, ν x v = 0 ↔
      ((0, v, 0) : Ambient 0 3 l) ∈ tangentSpace (Total.toAmbient '' σ₀.M) x.toAmbient :=
    fun x hx => (hcov hx).elim (hlocal σ₁ h₁ hν₁ x) (hlocal σ₂ h₂ hν₂ x)
  refine ⟨{ toPBordSimplex := σ₀
            normal := ν
            normal_eq_zero := fun x hx => ?_
            continuousOn_normal := fun x hx => (hboth x hx).1
            surjective_normal := fun x hx => ?_
            normal_eq_zero_iff := fun x hx => (hboth x hx).2 }, rfl, hν₁, hν₂⟩
  · exact (if_neg fun h => hx (h₁.subset h).1).trans
      (σ₂.normal_eq_zero x fun h => hx (h₂.subset h).1)
  · rcases hcov hx with h | h
    · rw [hν₁ x h]
      exact σ₁.surjective_normal x h
    · rw [hν₂ x h]
      exact σ₂.surjective_normal x h

/-- Gluing in the direction `i`.  Let `g₁` and `g₂` select the first `k₁ i + 1` and the last
`k₂ i + 1` of `k i + 1` intervals and all intervals of the other directions, and `c₁`, `c₂` the
interval that the two selections share.  Two families of oriented framed tangles that agree over
it, with their trivialisations, are the restrictions of exactly one family. -/
theorem existsUnique_glue_direction (i : Fin 3) (hk : k i = k₁ i + k₂ i) (hk₀ : k₀ i = 0)
    (hne : ∀ j, j ≠ i → k₁ j = k j ∧ k₂ j = k j ∧ k₀ j = k j)
    (g₁ : ∀ j, Fin (k₁ j + 1) →o Fin (k j + 1)) (g₂ : ∀ j, Fin (k₂ j + 1) →o Fin (k j + 1))
    (c₁ : ∀ j, Fin (k₀ j + 1) →o Fin (k₁ j + 1)) (c₂ : ∀ j, Fin (k₀ j + 1) →o Fin (k₂ j + 1))
    (hg₁ : ∀ j x, (g₁ j x : ℕ) = x)
    (hg₂ : ∀ j x, (g₂ j x : ℕ) = if j = i then (x : ℕ) + k₁ j else x)
    (hc₁ : ∀ j x, (c₁ j x : ℕ) = if j = i then k₁ j else x) (hc₂ : ∀ j x, (c₂ j x : ℕ) = x)
    (σ₁ : OrientedTangSimplex k₁ l) (σ₂ : OrientedTangSimplex k₂ l)
    (h : σ₁.reindex c₁ = σ₂.reindex c₂) :
    ∃! σ : OrientedTangSimplex k l, σ.reindex g₁ = σ₁ ∧ σ.reindex g₂ = σ₂ := by
  have hc : ∀ j, (σ₁.I j).reindex (c₁ j) = (σ₂.I j).reindex (c₂ j) := fun j =>
    congrArg (fun τ : OrientedTangSimplex k₀ l => τ.I j) h
  -- the intervals
  have hI : ∀ j, ∃ J : IntSimplex (k j) l,
      J.reindex (g₁ j) = σ₁.I j ∧ J.reindex (g₂ j) = σ₂.I j := by
    intro j
    by_cases hj : j = i
    · subst hj
      have e₁ : c₁ j 0 = Fin.last _ := Fin.ext ((hc₁ j 0).trans (if_pos rfl))
      have e₂ : c₂ j 0 = 0 := Fin.ext (hc₂ j 0)
      refine exists_intervals_append hk _ _ ?_ ?_ _ _ (hg₁ j)
        fun x => (hg₂ j x).trans (if_pos rfl)
      · rw [← e₁, ← e₂]
        exact congrArg (fun J : IntSimplex (k₀ j) l => J.a 0) (hc j)
      · rw [← e₁, ← e₂]
        exact congrArg (fun J : IntSimplex (k₀ j) l => J.b 0) (hc j)
    · obtain ⟨h1, h2, h0⟩ := hne j hj
      exact exists_intervals_same h1 h2 h0 _ _ _ _ (c₁ j) (c₂ j) (hg₁ j)
        (fun x => (hg₂ j x).trans (if_neg hj)) (fun x => (hc₁ j x).trans (if_neg hj)) (hc₂ j)
        (hc j)
  choose I hI₁ hI₂ using hI
  have hb₁ : boxFamily σ₁.I = boxFamily fun j => (I j).reindex (g₁ j) := by rw [funext hI₁]
  have hb₂ : boxFamily σ₂.I = boxFamily fun j => (I j).reindex (g₂ j) := by rw [funext hI₂]
  -- the selections are jointly onto and share one interval
  have hsurj : ∀ j (t : Fin (k j + 1)), (∃ u, g₁ j u = t) ∨
      (j = i ∧ k₁ j < t ∧ ∃ u, g₂ j u = t) := by
    intro j t
    by_cases ht : (t : ℕ) ≤ k₁ j
    · exact Or.inl ⟨⟨t, Nat.lt_succ_of_le ht⟩, Fin.ext (hg₁ _ _)⟩
    · obtain rfl : j = i := by
        by_contra hj
        have := (hne j hj).1
        omega
      exact Or.inr ⟨rfl, not_le.1 ht, ⟨(t : ℕ) - k₁ j, by omega⟩,
        Fin.ext (by rw [hg₂, if_pos rfl]; dsimp only; omega)⟩
  have hzero : ∀ j, g₁ j 0 = 0 := fun j => Fin.ext (hg₁ j 0)
  have hshared : g₂ i 0 = g₁ i (Fin.last _) := Fin.ext (by simp [hg₁, hg₂])
  have hlast₂ : ∀ j, g₂ j (Fin.last _) = Fin.last _ := fun j => Fin.ext <| by
    rw [hg₂]
    split_ifs with hj
    · subst hj
      simp [hk, add_comm]
    · simp [(hne j hj).2.1]
  have hlast₁ : ∀ j, j ≠ i → g₁ j (Fin.last _) = Fin.last _ ∧ g₂ j 0 = 0 := fun j hj =>
    ⟨Fin.ext (by simp [hg₁, (hne j hj).1]), Fin.ext (by simp [hg₂, hj])⟩
  have hcover : boxFamily I ⊆ boxFamily σ₁.I ∪ boxFamily σ₂.I := by
    intro q hq
    rw [hb₁, hb₂]
    by_cases hlt : q.1 i < (I i).b (g₁ i (Fin.last _)) q.2
    · refine Or.inl fun j => ⟨(congrArg (fun t => (I j).a t q.2) (hzero j)).trans_lt (hq j).1, ?_⟩
      by_cases hj : j = i
      · subst hj
        exact hlt
      · exact (hq j).2.trans_eq (congrArg (fun t => (I j).b t q.2) (hlast₁ j hj).1).symm
    · refine Or.inr fun j =>
        ⟨?_, (hq j).2.trans_eq (congrArg (fun t => (I j).b t q.2) (hlast₂ j)).symm⟩
      by_cases hj : j = i
      · subst hj
        exact (congrArg (fun t => (I j).a t q.2) hshared).trans_lt
          (((I j).lt _ _).trans_le (not_lt.1 hlt))
      · exact (congrArg (fun t => (I j).a t q.2) (hlast₁ j hj).2).trans_lt (hq j).1
  have hoverlap : ∀ q ∈ boxFamily σ₁.I, q ∈ boxFamily σ₂.I →
      q ∈ boxFamily fun j => (σ₁.I j).reindex (c₁ j) := by
    intro q hq₁ hq₂ j
    by_cases hj : j = i
    · subst hj
      have e : ∀ x, c₁ j x = Fin.last _ := fun x => Fin.ext ((hc₁ j x).trans (if_pos rfl))
      have e₂ : c₂ j 0 = 0 := Fin.ext (hc₂ j 0)
      constructor
      · change ((σ₁.I j).reindex (c₁ j)).a 0 q.2 < _
        rw [hc j]
        exact (congrArg (fun t => (σ₂.I j).a t q.2) e₂).trans_lt (hq₂ j).1
      · exact (hq₁ j).2.trans_eq (congrArg (fun t => (σ₁.I j).b t q.2) (e _)).symm
    · obtain ⟨h1, -, h0⟩ := hne j hj
      have e₀ : c₁ j 0 = 0 := Fin.ext (by simp [hc₁, hj])
      have e : c₁ j (Fin.last _) = Fin.last _ := Fin.ext (by simp [hc₁, hj, h1, h0])
      exact ⟨(congrArg (fun t => (σ₁.I j).a t q.2) e₀).trans_lt (hq₁ j).1,
        (hq₁ j).2.trans_eq (congrArg (fun t => (σ₁.I j).b t q.2) e).symm⟩
  have hshare : ∀ x : Total 0 3 l, x.2 ∈ boxFamily σ₁.I → x.2 ∈ boxFamily σ₂.I →
      (x ∈ σ₁.M ↔ x ∈ σ₂.M) ∧ (x ∈ σ₁.M → σ₁.normal x = σ₂.normal x) := by
    intro x hx₁ hx₂
    have hbox := hoverlap _ hx₁ hx₂
    have hbox' : x.2 ∈ boxFamily fun j => (σ₂.I j).reindex (c₂ j) :=
      (congrArg boxFamily (funext hc)).subset hbox
    refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩
    · exact ((congrArg (fun τ : OrientedTangSimplex k₀ l => τ.M) h).subset
        (show x ∈ (σ₁.reindex c₁).M from ⟨hx, hbox⟩)).1
    · exact ((congrArg (fun τ : OrientedTangSimplex k₀ l => τ.M) h).superset
        (show x ∈ (σ₂.reindex c₂).M from ⟨hx, hbox'⟩)).1
    · have hx' : x ∈ (σ₁.reindex c₁).M := ⟨hx, hbox⟩
      exact (reindex_normal c₁ σ₁ hx').symm.trans ((congrArg
        (fun τ : OrientedTangSimplex k₀ l => τ.normal x) h).trans
          (reindex_normal c₂ σ₂ (h ▸ hx')))
  have hM : σ₁.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    ext x
    constructor
    · rintro ⟨hx, hx₂⟩
      exact ⟨(hshare x (σ₁.subset_box x hx) hx₂).1.1 hx, σ₁.subset_box x hx⟩
    · rintro ⟨hx, hx₁⟩
      exact ⟨(hshare x hx₁ (σ₂.subset_box x hx)).1.2 hx, σ₂.subset_box x hx⟩
  have hcut : ∀ (j : Fin 3) (t : Fin (k j + 1)) (x : Total 0 3 l),
      x ∈ σ₁.M ∪ σ₂.M → (I j).a t x.2.2 ≤ x.2.1 j → x.2.1 j ≤ (I j).b t x.2.2 →
        (x ∈ σ₁.M ∧ ∃ u, (σ₁.I j).a u x.2.2 ≤ x.2.1 j ∧ x.2.1 j ≤ (σ₁.I j).b u x.2.2) ∨
        (x ∈ σ₂.M ∧ ∃ u, (σ₂.I j).a u x.2.2 ≤ x.2.1 j ∧ x.2.1 j ≤ (σ₂.I j).b u x.2.2) := by
    intro j t x hx ha hb
    rw [← hI₁ j, ← hI₂ j]
    rcases hsurj j t with ⟨u, rfl⟩ | ⟨rfl, ht, u, rfl⟩
    · rcases hx with hx | hx
      · exact Or.inl ⟨hx, u, ha, hb⟩
      · refine Or.inr ⟨hx, ?_⟩
        by_cases hj : j = i
        · subst hj
          refine ⟨0, (congrArg (fun J : IntSimplex (k₂ j) l => J.a 0 x.2.2) (hI₂ j)).trans_le
            (σ₂.subset_box x hx j).1.le, hb.trans ?_⟩
          exact ((I j).b_mono _ _ ((g₁ j).monotone (Fin.le_last u)) _).trans_eq
            (congrArg (fun t => (I j).b t x.2.2) hshared).symm
        · obtain ⟨h1, h2, -⟩ := hne j hj
          have e : g₂ j (u.cast (by rw [h1, h2])) = g₁ j u :=
            Fin.ext (by simp [hg₁, hg₂, hj])
          exact ⟨_, (congrArg (fun t => (I j).a t x.2.2) e).trans_le ha,
            hb.trans_eq (congrArg (fun t => (I j).b t x.2.2) e).symm⟩
    · rcases hx with hx | hx
      · refine Or.inl ⟨hx, Fin.last _, ((I j).a_mono _ _ ?_ _).trans ha,
        (σ₁.subset_box x hx j).2.le.trans_eq
          (congrArg (fun J : IntSimplex (k₁ j) l => J.b (Fin.last _) x.2.2) (hI₁ j)).symm⟩
        rw [← hshared]
        exact (g₂ j).monotone (Fin.zero_le u)
      · exact Or.inr ⟨hx, u, ha, hb⟩
  obtain ⟨σ₀, hσI, hσM⟩ := PBordSimplex.exists_glue I σ₁.toPBordSimplex σ₂.toPBordSimplex
    (hb₁ ▸ boxFamily_reindex_subset I g₁) (hb₂ ▸ boxFamily_reindex_subset I g₂) hcover hM hcut
  have hM₁ : σ₁.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I := by
    rw [hσM]
    exact Set.Subset.antisymm (fun x hx => ⟨Or.inl hx, σ₁.subset_box x hx⟩)
      fun x hx => hx.1.elim id fun hx₂ => (hM.superset ⟨hx₂, hx.2⟩).1
  have hM₂ : σ₂.M = σ₀.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I := by
    rw [hσM]
    exact Set.Subset.antisymm (fun x hx => ⟨Or.inr hx, σ₂.subset_box x hx⟩)
      fun x hx => hx.1.elim (fun hx₁ => (hM.subset ⟨hx₁, hx.2⟩).1) id
  obtain ⟨σ, rfl, hν₁, hν₂⟩ := exists_glue σ₀ σ₁ σ₂ hM₁ hM₂ hσM.subset fun x hx hx' =>
    (hshare x (σ₁.subset_box x hx) (σ₂.subset_box x hx')).2 hx
  have hbox₁ : (fun j => (σ.I j).reindex (g₁ j)) = σ₁.I := by rw [hσI]; exact funext hI₁
  have hbox₂ : (fun j => (σ.I j).reindex (g₂ j)) = σ₂.I := by rw [hσI]; exact funext hI₂
  have hp₁ : σ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ.I j).reindex (g₁ j)) = σ₁.M := by
    rw [hbox₁, ← hM₁]
  have hp₂ : σ.M ∩ Prod.snd ⁻¹' boxFamily (fun j => (σ.I j).reindex (g₂ j)) = σ₂.M := by
    rw [hbox₂, ← hM₂]
  refine ⟨σ, ⟨ext_normal (PBordSimplex.ext hbox₁ hp₁) fun x hx =>
      (reindex_normal g₁ σ hx).trans (hν₁ x (hp₁.subset hx)),
    ext_normal (PBordSimplex.ext hbox₂ hp₂) fun x hx =>
      (reindex_normal g₂ σ hx).trans (hν₂ x (hp₂.subset hx))⟩, ?_⟩
  rintro τ ⟨ht₁, ht₂⟩
  have hτI : τ.I = σ.I := by
    rw [hσI]
    funext j
    have e₁ := (congrArg (fun ρ : OrientedTangSimplex k₁ l => ρ.I j) ht₁).trans (hI₁ j).symm
    have e₂ := (congrArg (fun ρ : OrientedTangSimplex k₂ l => ρ.I j) ht₂).trans (hI₂ j).symm
    refine IntSimplex.ext (funext fun t => ?_) (funext fun t => ?_) <;>
      rcases hsurj j t with ⟨u, rfl⟩ | ⟨-, -, u, rfl⟩
    · exact congrArg (fun J : IntSimplex (k₁ j) l => J.a u) e₁
    · exact congrArg (fun J : IntSimplex (k₂ j) l => J.a u) e₂
    · exact congrArg (fun J : IntSimplex (k₁ j) l => J.b u) e₁
    · exact congrArg (fun J : IntSimplex (k₂ j) l => J.b u) e₂
  have hτ₁ : τ.M ∩ Prod.snd ⁻¹' boxFamily σ₁.I = σ₁.M := by
    rw [← hbox₁, ← hτI]
    exact congrArg (fun ρ : OrientedTangSimplex k₁ l => ρ.M) ht₁
  have hτ₂ : τ.M ∩ Prod.snd ⁻¹' boxFamily σ₂.I = σ₂.M := by
    rw [← hbox₂, ← hτI]
    exact congrArg (fun ρ : OrientedTangSimplex k₂ l => ρ.M) ht₂
  have hτn₁ : ∀ x ∈ σ₁.M, τ.normal x = σ₁.normal x := fun x hx => by
    subst ht₁
    exact (reindex_normal g₁ τ hx).symm
  have hτn₂ : ∀ x ∈ σ₂.M, τ.normal x = σ₂.normal x := fun x hx => by
    subst ht₂
    exact (reindex_normal g₂ τ hx).symm
  refine ext_normal (PBordSimplex.ext hτI ?_) fun x hx => ?_
  · rw [hσM]
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.union_subset
      (fun x hx => (hτ₁.superset hx).1) fun x hx => (hτ₂.superset hx).1)
    exact (hcover (hσI ▸ hτI ▸ τ.subset_box x hx)).imp (fun hb => hτ₁.subset ⟨hx, hb⟩)
      fun hb => hτ₂.subset ⟨hx, hb⟩
  · rcases hcover (hσI ▸ hτI ▸ τ.subset_box x hx) with hb | hb
    · have hx₁ := hτ₁.subset ⟨hx, hb⟩
      rw [hτn₁ x hx₁, hν₁ x hx₁]
    · have hx₂ := hτ₂.subset ⟨hx, hb⟩
      rw [hτn₂ x hx₂, hν₂ x hx₂]

end OrientedTangSimplex

/-- The strict Segal condition of the space of oriented framed tangles: in the slice in any
direction through any multi-index, two simplices of the levels `p` and `q` with the same last and
first vertex are the two parts of exactly one simplex of the level `p + q`. -/
theorem existsUnique_orientedTang_slice_glue (i : Fin 3) (k : Fin 3 → SimplexCategory) (p q : ℕ)
    (L : SimplexCategoryᵒᵖ)
    (σ₁ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋p⦌)).obj L)
    (σ₂ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋q⦌)).obj L)
    (h : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op).app L σ₁ =
      ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
        (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op).app L σ₂) :
    ∃! σ : ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).obj (op ⦋p + q⦌)).obj L,
      ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
          (@SimplexCategory.subinterval (p + q) 0 p (by omega)).op).app L σ = σ₁ ∧
        ((HigherCat.NUpleSimplicialSpace.slice OrientedTang i k).map
          (@SimplexCategory.subinterval (p + q) p q le_rfl).op).app L σ = σ₂ := by
  have hlen : ∀ (a : SimplexCategory) (j : Fin 3),
      ((HigherCat.sliceFunctor i k).obj a j).len = if j = i then a.len else (k j).len := by
    intro a j
    by_cases hj : j = i <;> simp [HigherCat.sliceFunctor, hj]
  refine OrientedTangSimplex.existsUnique_glue_direction i (by simp [hlen]) (by simp [hlen])
    (fun j hj => by simp [hlen, hj]) _ _ _ _ ?_ ?_ ?_ ?_ σ₁ σ₂ h <;> intro j x
  · refine (HigherTangle.sliceFunctor_map_val i k _ j x id fun y => ?_).trans (by simp)
    simp [SimplexCategory.subinterval]
  · refine (HigherTangle.sliceFunctor_map_val i k _ j x (· + p) fun y => rfl).trans ?_
    split_ifs with hj <;> simp [hlen, hj]
  · refine (HigherTangle.sliceFunctor_map_val i k _ j x (fun _ => p) fun y => rfl).trans ?_
    split_ifs with hj <;> simp [hlen, hj]
  · refine (HigherTangle.sliceFunctor_map_val i k _ j x (fun _ => 0) fun y => rfl).trans ?_
    split_ifs with hj
    · have h0 : ((HigherCat.sliceFunctor i k).obj ⦋0⦌ j).len = 0 := by simp [hlen, hj]
      exact (Nat.lt_one_iff.1 (x.2.trans_eq (congrArg (· + 1) h0))).symm
    · rfl

end HigherFusion

end
