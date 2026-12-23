import Canon.Lemmas.InfinityCat.Filtered.Eventual

/-!
# Eventually solvable problems in a finite fibre product

Let `q : X ⟶ B ⊗ K` be given with maps `m j : X ⟶ Y j` over `b j ▷ K`, for finitely many `j`,
such that maps to `X` are the families of maps to the `Y j` over one map to `B ⊗ K`, and let the
maps `r j : Y j ⟶ C j ⊗ K` be left fibrations.  A problem in `X` is solvable if the problems in
all components are: when one component is solved after transport along some edges of `K`, the
fillers found before are transported along the same edges.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3 (filtered colimits commute with
finite products of spaces).

## Main results

* `SSet.Eventual.IsFibreFamily`: maps to `X` are families of maps to the components.
* `SSet.Eventual.IsFibreFamily.solvable`: solvability componentwise.
-/

universe u v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.Eventual

variable {ι : Type v} {B K X : SSet.{u}} {q : X ⟶ B ⊗ K} {C Y : ι → SSet.{u}}
  {r : ∀ j, Y j ⟶ C j ⊗ K} {m : ∀ j, X ⟶ Y j} {b : ∀ j, B ⟶ C j}

/-- The maps `m j` exhibit `X`, over `B ⊗ K`, as the fibre product of the `Y j`. -/
structure IsFibreFamily (q : X ⟶ B ⊗ K) (r : ∀ j, Y j ⟶ C j ⊗ K) (m : ∀ j, X ⟶ Y j)
    (b : ∀ j, B ⟶ C j) : Prop where
  /-- The maps lie over those of the bases. -/
  over : ∀ j, m j ≫ r j = q ≫ b j ▷ K
  /-- A family over one map to the base comes from a map to `X`. -/
  exists_lift : ∀ {A : SSet.{u}} (v : A ⟶ B) (t : A ⟶ K) (f : ∀ j, A ⟶ Y j),
    (∀ j, f j ≫ r j = lift (v ≫ b j) t) → ∃ g : A ⟶ X, g ≫ q = lift v t ∧ ∀ j, g ≫ m j = f j
  /-- A map to `X` is determined by its components and its map to the base. -/
  hom_ext : ∀ {A : SSet.{u}} {g g' : A ⟶ X}, g ≫ q = g' ≫ q →
    (∀ j, g ≫ m j = g' ≫ m j) → g = g'

namespace IsFibreFamily

variable (hX : IsFibreFamily q r m b) {M N : SSet.{u}} {i : M ⟶ N} {v : N ⟶ B}

include hX in
/-- The component of a problem lies over the component of its base. -/
theorem comp_over {A : SSet.{u}} {g : A ⟶ X} {w : A ⟶ B} {t : A ⟶ K} (hg : g ≫ q = lift w t)
    (j : ι) : (g ≫ m j) ≫ r j = lift (w ≫ b j) t := by
  rw [Category.assoc, hX.over, reassoc_of% hg, lift_whiskerRight]

/-- The components outside `s` of a problem have fillers. -/
private def HasFillers (r : ∀ j, Y j ⟶ C j ⊗ K) (m : ∀ j, X ⟶ Y j) (b : ∀ j, B ⟶ C j)
    (i : M ⟶ N) (v : N ⟶ B) (k : K _⦋0⦌) (g : M ⟶ X) (s : Finset ι) : Prop :=
  ∀ j ∉ s, ∃ w : N ⟶ Y j, i ≫ w = g ≫ m j ∧ w ≫ r j = lift (v ≫ b j) (const k)

include hX in
/-- A problem is solvable if its components outside `s` have fillers and the problems in the
components are solvable. -/
private theorem solvable_of_hasFillers [DecidableEq ι] (hr : ∀ j, leftFibrations (r j))
    (hsolv : ∀ (j : ι) (k : K _⦋0⦌) (u : M ⟶ Y j),
      u ≫ r j = lift (i ≫ v ≫ b j) (const k) → Solvable (r j) i (v ≫ b j) k u)
    (s : Finset ι) : ∀ (k : K _⦋0⦌) (g : M ⟶ X), g ≫ q = lift (i ≫ v) (const k) →
      HasFillers r m b i v k g s → Solvable q i v k g := by
  induction s using Finset.induction with
  | empty =>
    intro k g hg hfill
    choose w hw hwr using fun j => hfill j (Finset.notMem_empty j)
    obtain ⟨W, hW, hWm⟩ := hX.exists_lift v (const k) w hwr
    have e : g = i ≫ W := hX.hom_ext (by rw [hg, Category.assoc, hW, comp_lift, comp_const])
      fun j => by rw [Category.assoc, hWm, hw]
    exact e ▸ Solvable.base W hW
  | insert a s ha ih =>
    suffices key : ∀ (k : K _⦋0⦌) (y : M ⟶ Y a), Solvable (r a) i (v ≫ b a) k y →
        ∀ g : M ⟶ X, g ≫ q = lift (i ≫ v) (const k) → g ≫ m a = y →
          HasFillers r m b i v k g (insert a s) → Solvable q i v k g by
      intro k g hg hfill
      have h := hX.comp_over hg a
      rw [Category.assoc i] at h
      exact key k _ (hsolv a k _ h) g hg rfl hfill
    intro k y hy
    induction hy with
    | base w hw =>
      intro g hg hga hfill
      refine ih _ g hg fun j hj => ?_
      by_cases hja : j = a
      · subst hja
        exact ⟨w, hga.symm, hw⟩
      · exact hfill j (by simp [hja, hj])
    | @step k k' y e H hH h₀ _ ihy =>
      intro g hg hga hfill
      have hcomp : ∀ j, ∃ G : M ⊗ Δ[1] ⟶ Y j,
          G ≫ r j = lift (fst _ _ ≫ i ≫ v ≫ b j) (snd _ _ ≫ e.toMap) ∧ ι₀ ≫ G = g ≫ m j ∧
            (j ∉ insert a s → ∃ w : N ⟶ Y j,
              i ≫ w = ι₁ ≫ G ∧ w ≫ r j = lift (v ≫ b j) (const k')) ∧
            ∀ h : j = a, HEq G H := by
        intro j
        by_cases hja : j = a
        · subst hja
          exact ⟨H, hH, h₀.trans hga.symm, fun hj => absurd (Finset.mem_insert_self _ _) hj,
            fun _ => HEq.rfl⟩
        · by_cases hj : j ∈ insert a s
          · obtain ⟨G, hG, hG₀⟩ := exists_transport (hr j) (g ≫ m j) (hX.comp_over hg j) e
            refine ⟨G, ?_, hG₀, fun h => absurd hj h, fun h => absurd h hja⟩
            rw [hG, Category.assoc i]
          · obtain ⟨w, hw, hwr⟩ := hfill j hj
            obtain ⟨G, hG, hG₀⟩ := exists_transport (hr j) w hwr e
            refine ⟨i ▷ Δ[1] ≫ G, ?_, ?_, fun _ => ⟨ι₁ ≫ G, ?_, ?_⟩, fun h => absurd h hja⟩
            · rw [Category.assoc, hG, comp_lift, whiskerRight_fst_assoc, whiskerRight_snd_assoc]
            · rw [← Category.assoc, ι₀_comp, Category.assoc, hG₀, hw]
            · rw [← Category.assoc ι₁, ι₁_comp, Category.assoc]
            · rw [Category.assoc, hG, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
      choose G hG hG₀ hGfill hGa using hcomp
      obtain ⟨L, hL, hLm⟩ := hX.exists_lift (fst M Δ[1] ≫ i ≫ v) (snd _ _ ≫ e.toMap) G
        (fun j => by rw [hG, Category.assoc, Category.assoc])
      have hL₁ : (ι₁ ≫ L) ≫ q = lift (i ≫ v) (const k') := by
        rw [Category.assoc, hL, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
      have hLg : ι₀ ≫ L = g := hX.hom_ext
        (by rw [hg, Category.assoc, hL, comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap])
        fun j => by rw [Category.assoc, hLm, hG₀]
      refine .step e L hL hLg (ihy (ι₁ ≫ L) hL₁ ?_ fun j hj => ?_)
      · rw [Category.assoc, hLm, eq_of_heq (hGa a rfl)]
      · obtain ⟨w, hw, hwr⟩ := hGfill j hj
        exact ⟨w, by rw [hw, Category.assoc, hLm], hwr⟩

include hX in
/-- A problem in a finite fibre product is solvable if the problems in the components are. -/
theorem solvable [Finite ι] (hr : ∀ j, leftFibrations (r j))
    (hsolv : ∀ (j : ι) (k : K _⦋0⦌) (u : M ⟶ Y j),
      u ≫ r j = lift (i ≫ v ≫ b j) (const k) → Solvable (r j) i (v ≫ b j) k u)
    {k : K _⦋0⦌} {g : M ⟶ X} (hg : g ≫ q = lift (i ≫ v) (const k)) : Solvable q i v k g := by
  classical
  have := Fintype.ofFinite ι
  exact hX.solvable_of_hasFillers hr hsolv Finset.univ k g hg
    fun j hj => absurd (Finset.mem_univ j) hj

end IsFibreFamily

end SSet.Eventual
