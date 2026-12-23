import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Arrows out of a coCartesian section form a left fibration

Let `q : N ⟶ S` be an inner fibration, `d : I ⟶ N` a map over a simplicial subset `ι : I ⟶ S` that
carries every edge to a coCartesian edge, and `ev : A ⊗ I ⟶ N` a family over `ι`.  A horn
`Λ[n, 0]` in the vertical arrows from `d` to `ev` is filled by deforming the simplex onto the horn
(Lurie, *Higher topos theory*, Lemma 2.1.2.6 and Proposition 2.4.1.8), so the projection to
`A ⊗ I` is a left fibration.

## Main results

* `InfinityCat.exists_lift_cylinder_horn_zero`: cylinders with given ends over a horn `Λ[n, 0]`.
* `InfinityCat.vertArrows.leftFibrations_π₁`: the projection is a left fibration.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A I N S : SSet.{u}}

/-- The retraction of `Δ[1] ⊗ Δ[n + 1]` onto `Δ[n + 1]` that sends the vertex `(0, 1)` to `0`. -/
def arrowsHornRetraction (n : ℕ) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] :=
  mapOfPair
    ⟨fun w => if w.1 = 0 ∧ w.2 = 1 then 0 else w.2, fun a b h => by
      dsimp only
      by_cases hb : b.1 = 0 ∧ b.2 = 1
      · have ha₁ : a.1 = 0 := le_antisymm (h.1.trans hb.1.le) (Fin.zero_le _)
        rw [if_pos hb]
        by_cases ha : a.2 = 1
        · rw [if_pos ⟨ha₁, ha⟩]
        · rw [if_neg fun h' => ha h'.2]
          have h₂ : a.2.val ≤ (1 : Fin (n + 2)).val := Fin.le_def.1 (h.2.trans hb.2.le)
          have h₃ : a.2.val ≠ (1 : Fin (n + 2)).val := fun e => ha (Fin.ext e)
          rw [Fin.val_one] at h₂ h₃
          exact Fin.le_def.2 (by rw [Fin.val_zero]; omega)
      · rw [if_neg hb]
        by_cases ha : a.1 = 0 ∧ a.2 = 1
        · rw [if_pos ha]
          exact Fin.zero_le _
        · rw [if_neg ha]
          exact h.2⟩

theorem arrowsHornRetraction_vertex {n : ℕ} {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d)
    (z : (Δ[n + 1] : SSet.{u}).obj d) (l) :
    stdSimplex.asOrderHom ((arrowsHornRetraction n).app d (s, z)) l =
      if stdSimplex.asOrderHom s l = 0 ∧ stdSimplex.asOrderHom z l = 1 then 0
      else stdSimplex.asOrderHom z l :=
  rfl

theorem endIncl_one_arrowsHornRetraction (n : ℕ) :
    endIncl 1 _ ≫ arrowsHornRetraction.{u} n = 𝟙 (Δ[n + 1] : SSet.{u}) := by
  ext d z
  refine asOrderHom_injective fun l => ?_
  refine (arrowsHornRetraction_vertex _ z l).trans (if_neg fun h => ?_)
  exact absurd (show (1 : Fin 2) = 0 from h.1) (by decide)

theorem endIncl_zero_arrowsHornRetraction_mem (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (z : (Δ[n + 1] : SSet.{u}).obj d) :
    (endIncl 0 _ ≫ arrowsHornRetraction n).app d z ∈ (Λ[n + 1, 0] : Subcomplex.{u} _).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
  refine ⟨1, ?_⟩
  rintro (⟨l, hl⟩ | hl)
  · have hv := (arrowsHornRetraction_vertex (endSimplex d 0) z l).symm.trans hl
    by_cases h : stdSimplex.asOrderHom z l = 1
    · rw [if_pos ⟨rfl, h⟩] at hv
      exact absurd hv (by simp)
    · rw [if_neg fun h' => h h'.2] at hv
      exact h hv
  · exact absurd (Set.mem_singleton_iff.1 hl) (by simp)

theorem arrowsHornRetraction_mem (n : ℕ) {d : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj d)
    (z : (Δ[n + 1] : SSet.{u}).obj d) (hz : z ∈ (Λ[n + 1, 0] : Subcomplex.{u} _).obj d) :
    (arrowsHornRetraction n).app d (s, z) ∈ (Λ[n + 1, 0] : Subcomplex.{u} _).obj d := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz ⊢
  obtain ⟨j, hj⟩ := hz
  have hj0 : j ≠ 0 := fun h => hj (Or.inr h)
  refine ⟨j, ?_⟩
  rintro (⟨l, hl⟩ | hl)
  · have hv := (arrowsHornRetraction_vertex s z l).symm.trans hl
    by_cases h : stdSimplex.asOrderHom s l = 0 ∧ stdSimplex.asOrderHom z l = 1
    · rw [if_pos h] at hv
      exact hj0 hv.symm
    · rw [if_neg h] at hv
      exact hj (Or.inl ⟨l, hv⟩)
  · exact hj (Or.inr hl)

/-- Cylinders with given ends over a horn `Λ[n, 0]` extend over an inner fibration when the start
carries edges to coCartesian ones. -/
theorem exists_lift_cylinder_horn_zero (q : N ⟶ S) [InnerFibration q] {n : ℕ}
    (e : Fin 2 → (Δ[n + 1] ⟶ N)) (H : Δ[1] ⊗ (Λ[n + 1, 0] : SSet.{u}) ⟶ N) (b : Δ[n + 1] ⟶ S)
    (he : ∀ ε, endIncl ε _ ≫ H = Λ[n + 1, 0].ι ≫ e ε) (heb : ∀ ε, e ε ≫ q = b)
    (hH : H ≫ q = snd _ _ ≫ Λ[n + 1, 0].ι ≫ b)
    (hco : ∀ z, IsCoCartesianEdge q ((e 0).app _ z)) :
    ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ N,
      (∀ ε, endIncl ε _ ≫ l = e ε) ∧ Δ[1] ◁ Λ[n + 1, 0].ι ≫ l = H ∧ l ≫ q = snd _ _ ≫ b := by
  let Λ : (Δ[n + 1] : SSet.{u}).Subcomplex := Λ[n + 1, 0]
  obtain ⟨w, hwe, hwc⟩ := endsUnion.exists_desc Λ.ι e H he
  let R : Δ[1] ⊗ (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[n + 1] :=
    lift (snd _ _ ≫ fst _ _) ((Δ[1] : SSet.{u}) ◁ snd _ _ ≫ arrowsHornRetraction n)
  have hRA : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (endsUnion Λ.ι).ι ≫ R) ≤ endsUnion Λ.ι := by
    rintro d _ ⟨⟨s, ⟨x, (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨⟨t, a, ha⟩, rfl⟩⟩⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨(arrowsHornRetraction n).app d (s, a), Prod.ext rfl rfl⟩)
    · exact Or.inl (Or.inr ⟨(arrowsHornRetraction n).app d (s, a), Prod.ext rfl rfl⟩)
    · exact Or.inr ⟨(t, ⟨_, arrowsHornRetraction_mem n s a ha⟩), Prod.ext rfl rfl⟩
  have hR₀ : Subcomplex.range (endIncl 0 _ ≫ R) ≤ endsUnion Λ.ι := by
    rintro d _ ⟨⟨t, a⟩, rfl⟩
    exact Or.inr ⟨(t, ⟨_, endIncl_zero_arrowsHornRetraction_mem n a⟩), Prod.ext rfl rfl⟩
  have hwq : w ≫ q = (endsUnion Λ.ι).ι ≫ snd _ _ ≫ b := by
    refine endsUnion.hom_ext _ (fun ε => ?_) ?_
    · rw [← Category.assoc, hwe, heb, ← Category.assoc, endsUnion.ofEnd_ι, lift_snd_assoc,
        Category.id_comp]
    · rw [← Category.assoc, hwc, hH, ← Category.assoc (endsUnion.ofCylinder Λ.ι),
        endsUnion.ofCylinder_ι, whiskerLeft_snd_assoc]
  have hA : ∀ x : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, x ∈ (endsUnion Λ.ι).obj (op ⦋0⦌) := fun x => by
    obtain ⟨ε, k, rfl⟩ := exists_endIncl_app_eq x
    exact ((endsUnion.ofEnd Λ.ι ε).app _ k).2
  obtain ⟨L, hLA, -, hLq⟩ := exists_lift_homotopy_zero (p := q) (endsUnion Λ.ι) hA
    (Subcomplex.lift _ hRA ≫ w) (Subcomplex.lift _ hR₀ ≫ w) (R ≫ snd _ _ ≫ b)
    (by
      simp only [← Category.assoc]
      refine congrArg (· ≫ w) ((cancel_mono (endsUnion Λ.ι).ι).1 ?_)
      simp only [Category.assoc, Subcomplex.lift_ι]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl)
    (by rw [Category.assoc, hwq, Subcomplex.lift_ι_assoc, Category.assoc])
    (by rw [Category.assoc, hwq, Subcomplex.lift_ι_assoc, Category.assoc])
    (fun m x _ hx => by
      let k := (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op x.2
      have hfirst : stdSimplex.asOrderHom x.1 0 = 0 := by
        by_contra h
        refine hx (Or.inl (Or.inr ⟨x.2, Prod.ext (asOrderHom_injective fun l => ?_) rfl⟩))
        have key : ∀ a c : Fin 2, a ≤ c → a ≠ 0 → (1 : Fin 2) = c := by decide
        exact key _ _ ((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le l)) h
      have e₁ : (⟨(Δ[1] ⊗ Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op x, hA _⟩ : (endsUnion Λ.ι : SSet.{u}) _⦋0⦌) =
            (endsUnion.ofEnd Λ.ι 0).app _ k :=
        Subtype.ext (Prod.ext (asOrderHom_injective fun _ => hfirst) rfl)
      refine (congrArg (fun z => IsCoCartesianEdge q
        (cylinderEdge (Subcomplex.lift _ hRA ≫ w) z)) e₁).mpr ?_
      rw [← cylinderEdge_whiskerLeft]
      have e₂ : (Δ[1] : SSet.{u}) ◁ endsUnion.ofEnd Λ.ι 0 ≫ Subcomplex.lift _ hRA =
          arrowsHornRetraction n ≫ endsUnion.ofEnd Λ.ι 0 := by
        rw [← cancel_mono (endsUnion Λ.ι).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
          endsUnion.ofEnd_ι, ← whiskerLeft_comp_assoc, endsUnion.ofEnd_ι]
        exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => rfl
      rw [reassoc_of% e₂, hwe, cylinderEdge_comp]
      exact hco _)
  have hback : endIncl 1 _ ≫ Subcomplex.lift _ hRA = 𝟙 (endsUnion Λ.ι : SSet.{u}) := by
    rw [← cancel_mono (endsUnion Λ.ι).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp,
      ← Category.assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Prod.ext rfl
      (congrArg (fun f : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] => f.app d x.1.2)
        (endIncl_one_arrowsHornRetraction n))
  have hL₁ : (endsUnion Λ.ι).ι ≫ endIncl 1 _ ≫ L = w := by
    rw [endIncl_naturality_assoc, hLA, reassoc_of% hback]
  refine ⟨endIncl 1 _ ≫ L, fun ε => ?_, ?_, ?_⟩
  · rw [← endsUnion.ofEnd_ι Λ.ι ε, Category.assoc, hL₁, hwe]
  · rw [← endsUnion.ofCylinder_ι Λ.ι, Category.assoc, hL₁, hwc]
  · rw [Category.assoc, hLq]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg (fun z => b.app d z)
      (congrArg (fun f : (Δ[n + 1] : SSet.{u}) ⟶ Δ[n + 1] => f.app d x.2)
        (endIncl_one_arrowsHornRetraction n))

namespace vertArrows

/-- The vertical arrows from a coCartesian section to a family form a left fibration over the
parameters of the family. -/
theorem leftFibrations_π₁ {q : N ⟶ S} [InnerFibration q] {ι : I ⟶ S} [Mono ι] {ev : A ⊗ I ⟶ N}
    (hev : ev ≫ q = snd A I ≫ ι) {d : I ⟶ N} (hd : d ≫ q = ι)
    (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge q (d.app _ f)) :
    SSet.leftFibrations (π₁ q d ev) := by
  rintro _ _ _ ⟨i, hi⟩
  refine ⟨fun {u v} sq => ?_⟩
  rename_i n
  have hu : u ≫ π₀ q d ev = (Λ[n + 1, i] : Subcomplex.{u} _).ι ≫ v ≫ snd A I := by
    have h := π₁_comp_proj u
    rw [hd, hev, reassoc_of% sq.w] at h
    exact (cancel_mono ι).1 (by simpa only [Category.assoc] using h.symm)
  have he : ∀ ε, endIncl ε _ ≫ arrow u =
      (Λ[n + 1, i] : Subcomplex.{u} _).ι ≫ (![v ≫ snd A I ≫ d, v ≫ ev] : Fin 2 → _) ε := fun ε => by
    match ε with
    | 0 =>
      change _ = _ ≫ v ≫ snd A I ≫ d
      rw [endIncl_zero_arrow, reassoc_of% hu]
    | 1 =>
      change _ = _ ≫ v ≫ ev
      rw [endIncl_one_arrow, reassoc_of% sq.w]
  have heb : ∀ ε, (![v ≫ snd A I ≫ d, v ≫ ev] : Fin 2 → _) ε ≫ q = v ≫ snd A I ≫ ι := fun ε => by
    match ε with
    | 0 =>
      change (v ≫ snd A I ≫ d) ≫ q = _
      rw [Category.assoc, Category.assoc, hd]
    | 1 =>
      change (v ≫ ev) ≫ q = _
      rw [Category.assoc, hev]
  have hHq : arrow u ≫ q = snd _ _ ≫ (Λ[n + 1, i] : Subcomplex.{u} _).ι ≫ v ≫ snd A I ≫ ι := by
    rw [arrow_comp_proj, hd, reassoc_of% hu]
  obtain ⟨H, hH, hH', hHb⟩ : ∃ H : Δ[1] ⊗ Δ[n + 1] ⟶ N,
      (∀ ε, endIncl ε _ ≫ H = (![v ≫ snd A I ≫ d, v ≫ ev] : Fin 2 → _) ε) ∧
        (Δ[1] : SSet.{u}) ◁ (Λ[n + 1, i] : Subcomplex.{u} _).ι ≫ H = arrow u ∧
          H ≫ q = snd _ _ ≫ v ≫ snd A I ≫ ι := by
    by_cases hi0 : i = 0
    · subst hi0
      exact exists_lift_cylinder_horn_zero q _ _ _ he heb hHq fun z => hdc _
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by
        have h1 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have h2 : i.val < n + 1 := hi
        omega⟩
      exact exists_lift_cylinder_horn q (Fin.pos_iff_ne_zero.2 hi0) hi _ _ (snd _ _ ≫ _) he
        (fun ε => by rw [lift_snd_assoc, Category.id_comp, heb])
        (by rw [hHq, whiskerLeft_snd_assoc])
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := d) (f₁ := ev) (v ≫ snd A I) v H
    (by rw [hH 0]; exact (Category.assoc _ _ _).symm) (hH 1)
    (by rw [hHb, Category.assoc, hd])
  refine ⟨⟨⟨m, hom_ext ?_ ?_ ?_, hm₁⟩⟩⟩
  · rw [Category.assoc, hm₀, hu]
  · rw [Category.assoc, hm₁, sq.w]
  · rw [arrow_comp, hma, hH']

end vertArrows

end InfinityCat
