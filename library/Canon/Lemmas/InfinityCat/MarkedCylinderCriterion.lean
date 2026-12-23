import Canon.Lemmas.InfinityCat.MarkedCylinderSkeleton

/-!
# A criterion for extension over mapping cylinders

Over a quasicategory, coCartesian sections extend from the end `1` of the cylinder of a map to a
base as soon as they do so over every vertex of the base and, over every simplex, the pulled back
family is deformed onto its part over the first vertex. The cylinder over a simplex is then built
from three pairs: the part over the first vertex, the copy of the simplex, which is pulled to its
first vertex, and the product of the family with the interval.

## Main results

* `InfinityCat.MappingFamily.extends_simplex_top`.
* `InfinityCat.MappingFamily.extends_cell`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MappingFamily

/-- The simplices of an interval in its boundary are the constant ones. -/
theorem mem_boundary_one_iff {Δ : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj Δ) :
    t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj Δ ↔
      t = endSimplex Δ 0 ∨ t = endSimplex Δ 1 := by
  induction Δ using Opposite.rec with | _ m
  induction m using SimplexCategory.rec with | _ m
  constructor
  · intro ht
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range t).1 ht
    fin_cases j
    · exact Or.inr (stdSimplex.ext _ _ fun k => (Fin.eq_one_of_ne_zero _ fun h => hj ⟨k, h⟩))
    · refine Or.inl (stdSimplex.ext _ _ fun k => ?_)
      exact (Fin.eq_zero_or_eq_succ (stdSimplex.asOrderHom t k : Fin 2)).resolve_right
        fun ⟨i, hi⟩ => hj ⟨k, hi.trans (congrArg Fin.succ (Subsingleton.elim i 0))⟩
  · rintro (rfl | rfl)
    · exact (mem_boundary_iff_notMem_range _).2 ⟨1, fun ⟨k, hk⟩ => zero_ne_one hk⟩
    · exact (mem_boundary_iff_notMem_range _).2 ⟨0, fun ⟨k, hk⟩ => one_ne_zero hk⟩

/-- The first vertex of a simplex. -/
noncomputable abbrev firstVertex (n : ℕ) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

/-- The simplices over the first vertex are the constant ones. -/
theorem mem_ofSimplex_firstVertex {n : ℕ} {Δ : SimplexCategoryᵒᵖ}
    (s : (Δ[n] : SSet.{u}).obj Δ) :
    s ∈ (Subcomplex.ofSimplex (firstVertex.{u} n)).obj Δ ↔
      ∀ k, stdSimplex.asOrderHom s k = 0 := by
  constructor
  · rintro ⟨f, rfl⟩ k
    rfl
  · intro hs
    exact ⟨(SimplexCategory.const Δ.unop ⦋0⦌ 0).op, stdSimplex.ext _ _ fun k => (hs k).symm⟩

variable {X S W B : SSet.{u}} {p : X ⟶ S} {r : W ⟶ B} (h : W ⊗ Δ[1] ⟶ S) (v : B ⟶ S)
  (hv : ι₀ ≫ h = r ≫ v) [Quasicategory S]

/-- Over a simplex whose family is deformed onto the part over the first vertex, coCartesian
sections extend from the end `1` of the cylinder when they do so over the first vertex. -/
theorem extends_simplex_top (hp : IsCoCartesianFibration p)
    (hvertex : ∀ b : Δ[0] ⟶ B, MarkedPair.Extends p (desc r b h v hv) (top r b) ⊤)
    {n : ℕ} (y : Δ[n] ⟶ B)
    (hdef : ∃ H : Δ[1] ⊗ (family r y : SSet.{u}) ⟶ (family r y : SSet.{u}),
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
      Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
        (Subcomplex.ofSimplex (firstVertex n)).preimage (toBase r y) ∧
      Subcomplex.range (Δ[1] ◁ ((Subcomplex.ofSimplex (firstVertex n)).preimage (toBase r y)).ι ≫
        H) ≤ (Subcomplex.ofSimplex (firstVertex n)).preimage (toBase r y)) :
    MarkedPair.Extends p (desc r y h v hv) (top r y) ⊤ := by
  obtain ⟨H, hH₁, hH₀, hHA⟩ := hdef
  let V₀ : (Δ[n] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex (firstVertex n)
  let A₀ : (family r y : SSet.{u}).Subcomplex := V₀.preimage (toBase r y)
  let g : (Δ[0] : SSet.{u}) ⟶ Δ[n] := yonedaEquiv.symm (firstVertex n)
  have hgV : Subcomplex.range g = V₀ := by
    rw [Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply]
  -- over the first vertex
  have ha : MarkedPair.Extends p (desc r y h v hv) (top r y) (top r y ⊔ part r y V₀) := by
    have h' := extends_part_range (p := p) r h v hv y g ⊥
      (fun Δ s s' _ _ => stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _) (by
        rw [show (⊥ : (Δ[n] : SSet.{u}).Subcomplex).preimage g = ⊥ from
          le_bot_iff.1 fun _ _ hx => hx, part_bot, sup_bot_eq]
        exact hvertex _)
    rwa [part_bot, sup_bot_eq, hgV] at h'
  -- the copy of the simplex
  let P : (cylinder r y).Subcomplex := top r y ⊔ part r y V₀
  have hb : MarkedPair.Extends p (desc r y h v hv) P (P ⊔ Subcomplex.range (inr r y)) := by
    refine MarkedPair.Extends.image (inr r y) (P' := V₀) (Q' := ⊤)
      (by rw [Subcomplex.image_top]) ?_ ?_ (fun Δ a b _ _ hab _ => inr_injective Δ hab) ?_
    · rintro Δ k ⟨-, hk | hk⟩
      · exact absurd hk (inr_notMem_top k)
      · exact (inr_mem_part k).1 hk
    · exact fun Δ k hk => Or.inr ((inr_mem_part k).2 hk)
    · refine MarkedPair.Extends.of_deformation hp V₀ (pullToZero n) (lift_one_pullToZero n) ?_ ?_
      · rw [lift_zero_pullToZero]
        rintro Δ _ ⟨k, rfl⟩
        exact (mem_ofSimplex_firstVertex _).2 fun _ => rfl
      · rintro Δ _ ⟨⟨t, k⟩, rfl⟩
        refine (mem_ofSimplex_firstVertex _).2 fun l => ?_
        refine (asOrderHom_pullToZero n _ l).trans ?_
        split_ifs
        · rfl
        · exact (mem_ofSimplex_firstVertex k.1).1 k.2 l
  -- the cylinder part
  have hc : MarkedPair.Extends p (desc r y h v hv) (P ⊔ Subcomplex.range (inr r y)) ⊤ := by
    refine MarkedPair.Extends.image (inl r y)
      (P' := A₀.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) (Q' := ⊤) ?_ ?_ ?_
      (fun Δ a b _ _ hab ha => eq_of_inl_eq hab fun ha' => ha
        ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ((mem_boundary_one_iff _).2 (Or.inl ha')))))
      (MarkedPair.Extends.prod_interval hp A₀
        (fun _ => MarkedPair.Extends.of_deformation hp A₀ H hH₁ hH₀ hHA) _)
    · refine (top_le_iff.1 fun Δ c _ => ?_).symm
      rcases eq_inl_or_eq_inr c with ⟨x, rfl⟩ | ⟨k, rfl⟩
      · exact Or.inr ⟨x, trivial, rfl⟩
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
    · rintro Δ x ⟨-, (hx | hx) | ⟨k, hk⟩⟩
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((mem_boundary_one_iff _).2 (Or.inr ((inl_mem_top x).1 hx))))
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ((inl_mem_part x).1 hx))
      · exact (Subcomplex.mem_unionProd_iff _ _ _).2
          (Or.inl ((mem_boundary_one_iff _).2 (Or.inl ((inl_eq_inr_iff x k).1 hk.symm).1)))
    · intro Δ x hx
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with hx | hx
      · rcases (mem_boundary_one_iff _).1 hx with hx | hx
        · exact Or.inr ⟨_, ((inl_eq_inr_iff x _).2 ⟨hx, rfl⟩).symm⟩
        · exact Or.inl (Or.inl ((inl_mem_top x).2 hx))
      · exact Or.inl (Or.inr ((inl_mem_part x).2 hx))
  exact (ha.trans hb).trans hc

/-- CoCartesian sections extend over the cylinder of every simplex relative to its boundary when
they extend over those of the vertices and every family over a simplex is deformed onto its part
over the first vertex. -/
theorem extends_cell (hp : IsCoCartesianFibration p)
    (hvertex : ∀ b : Δ[0] ⟶ B, MarkedPair.Extends p (desc r b h v hv) (top r b) ⊤)
    (hdef : ∀ (n : ℕ) (y : Δ[n + 1] ⟶ B),
      ∃ H : Δ[1] ⊗ (family r y : SSet.{u}) ⟶ (family r y : SSet.{u}),
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = 𝟙 _ ∧
        Subcomplex.range (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) ≤
          (Subcomplex.ofSimplex (firstVertex (n + 1))).preimage (toBase r y) ∧
        Subcomplex.range (Δ[1] ◁ ((Subcomplex.ofSimplex (firstVertex (n + 1))).preimage
          (toBase r y)).ι ≫ H) ≤
          (Subcomplex.ofSimplex (firstVertex (n + 1))).preimage (toBase r y))
    (m : ℕ) (z : Δ[m] ⟶ B) :
    MarkedPair.Extends p (desc r z h v hv) (top r z ⊔ part r z ∂Δ[m]) ⊤ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | n
    · rw [boundary_zero, part_bot, sup_bot_eq]
      exact hvertex z
    · refine MarkedPair.Extends.cancel hp ?_
        (extends_simplex_top h v hv hp hvertex z (hdef n z)) le_top
      have h' := extends_top_skeleton (p := p) r h v hv (N := n + 1) (fun m hm => ih m hm) z
      rwa [skeleton_stdSimplex] at h'

end InfinityCat.MappingFamily
