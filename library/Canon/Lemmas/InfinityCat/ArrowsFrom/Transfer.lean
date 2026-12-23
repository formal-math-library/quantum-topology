import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction

/-!
# Final arrows along trivial fibrations and products

A commutative square of a functor `F' : C' ⟶ D'` over a functor `F : C ⟶ D` with trivial
fibrations as its two sides identifies the arrows out of values of `F'` that are final over their
targets with those of `F`.  For a product `A ◁ h` an arrow is final over its target when its first
component is invertible and its second component is final for `h`.

## Main results

* `InfinityCat.arrowsFrom.map`: the map of arrows given by a commutative square.
* `InfinityCat.arrowsFrom.isFinalOver_map_iff`: invariance along trivial fibrations.
* `InfinityCat.arrowsFrom.isFinalOver_whiskerLeft`: final arrows for a product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.arrowsFrom

variable {C C' D D' : SSet.{u}} {F : C ⟶ D} {F' : C' ⟶ D'} {a : C' ⟶ C} {b : D' ⟶ D}
  (w : F' ≫ b = a ≫ F)

/-- The map of arrows given by a commutative square. -/
noncomputable def map : arrowsFrom F' ⟶ arrowsFrom F :=
  mk (base F' ≫ a) (homotopy (𝟙 (arrowsFrom F')) ≫ b)
    (by rw [← Category.assoc, ι₀_homotopy, Category.id_comp, Category.assoc, w, Category.assoc])

/-- The object of the image of an arrow. -/
theorem map_base : map w ≫ base F = base F' ≫ a :=
  mk_base _ _ _

/-- The homotopy of the image of a family of arrows. -/
theorem homotopy_map {Z : SSet.{u}} (f : Z ⟶ arrowsFrom F') :
    homotopy (f ≫ map w) = homotopy f ≫ b := by
  rw [homotopy_comp, map, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id]

/-- The target of the image of an arrow. -/
theorem map_π : map w ≫ π F = π F' ≫ b := by
  rw [← ι₁_homotopy, map, homotopy_mk, ← Category.assoc, ι₁_homotopy, Category.id_comp]

variable (ha : (MorphismProperty.monomorphisms SSet.{u}).rlp a)
  (hb : (MorphismProperty.monomorphisms SSet.{u}).rlp b)
include ha hb

/-- Arrows lift along a square of trivial fibrations, relative to a simplicial subset and over
given lifts of the targets. -/
theorem exists_lift_map {K : SSet.{u}} (A : K.Subcomplex) (m' : (A : SSet.{u}) ⟶ arrowsFrom F')
    (m : K ⟶ arrowsFrom F) (t : K ⟶ D') (hm : A.ι ≫ m = m' ≫ map w) (ht : A.ι ≫ t = m' ≫ π F')
    (htm : t ≫ b = m ≫ π F) :
    ∃ l : K ⟶ arrowsFrom F', A.ι ≫ l = m' ∧ l ≫ map w = m ∧ l ≫ π F' = t := by
  obtain ⟨c, hc, hca⟩ := exists_lift_of_rlp_mono ha A.ι (m' ≫ base F') (m ≫ base F)
    (by rw [← Category.assoc, hm, Category.assoc, Category.assoc, map_base])
  obtain ⟨f, hf₀, hf₁, hfA⟩ := exists_glueEnds A (homotopy m') (c ≫ F') t
    (by rw [ι₀_homotopy, ← hc, Category.assoc]) (by rw [ι₁_homotopy, ht])
  have h₀ : (c ≫ F') ≫ b = ι₀ ≫ homotopy m := by
    rw [ι₀_homotopy, Category.assoc, w, reassoc_of% hca, Category.assoc]
  have h₁ : t ≫ b = ι₁ ≫ homotopy m := by rw [ι₁_homotopy, htm]
  have hA : homotopy m' ≫ b = A.ι ▷ Δ[1] ≫ homotopy m := by
    rw [← homotopy_map w, ← hm, homotopy_comp]
  have hA' : ∀ (d : SimplexCategoryᵒᵖ) (z : ((A : SSet.{u}) ⊗ Δ[1]).obj d),
      b.app d ((homotopy m').app d z) = (homotopy m).app d ((A.ι ▷ Δ[1]).app d z) := fun d z => by
    rw [← NatTrans.comp_app_apply, hA, NatTrans.comp_app_apply]
  have hfb : f ≫ b = Subcomplex.ι _ ≫ homotopy m := by
    ext d y
    obtain ⟨⟨x, s⟩, hy⟩ := y
    change b.app d (f.app d ⟨(x, s), hy⟩) = (homotopy m).app d (x, s)
    rcases (Subcomplex.mem_unionProd_iff A _ (x, s)).1 hy with h | h
    · obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary h
      obtain rfl : s = endSimplex d j := hj
      match j with
      | 0 =>
        exact (congrArg (b.app d) (hf₀ d _ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) x)
      | 1 =>
        exact (congrArg (b.app d) (hf₁ d _ rfl)).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) x)
    · refine (congrArg (b.app d) (hfA d _ h)).trans ((hA' d _).trans ?_)
      rfl
  obtain ⟨H, hH, hHb⟩ := exists_lift_of_rlp_mono hb
    (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι f (homotopy m) hfb
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d) (j : Fin 2), (x, endSimplex d j) ∈
      (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d := fun d x j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hH₀ : ι₀ ≫ H = c ≫ F' := by
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨_, hend d x 0⟩).trans
      (hf₀ d _ rfl)
  have hH₁ : ι₁ ≫ H = t := by
    ext d x
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨_, hend d x 1⟩).trans
      (hf₁ d _ rfl)
  refine ⟨mk c H hH₀, hom_ext ?_ ?_, hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, mk_base, hc]
  · rw [homotopy_comp, homotopy_mk]
    ext d ⟨x, s⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d)
      ⟨(x.1, s), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.2)⟩).trans (hfA d _ x.2)
  · rw [Category.assoc, map_base, ← Category.assoc, mk_base, hca]
  · rw [homotopy_map, homotopy_mk, hHb]
  · rw [← ι₁_homotopy, homotopy_mk, hH₁]

/-- Finality over the targets is reflected and preserved along a square of trivial fibrations. -/
theorem isFinalOver_map_iff (z : (arrowsFrom F') _⦋0⦌) :
    IsFinalOver (π F) ((map w).app _ z) ↔ IsFinalOver (π F') z := by
  refine ⟨fun hz n σ τ hστ hlast => ?_, fun hz n σ τ hστ hlast => ?_⟩
  · obtain ⟨l, hlσ, hlτ⟩ := hz n (σ ≫ map w) (τ ≫ b)
      (by rw [Category.assoc, map_π, reassoc_of% hστ]) (congrArg ((map w).app _) hlast)
    obtain ⟨l', hl', -, hl'τ⟩ :=
      exists_lift_map w ha hb ∂Δ[n + 1] σ l τ hlσ hστ.symm hlτ.symm
    exact ⟨l', hl', hl'τ⟩
  · let pm : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
    let P : (∂Δ[n + 1] : SSet.{u}).Subcomplex := Subcomplex.ofSimplex pm
    have hP : ∀ {X : SSet.{u}} (φ ψ : (P : SSet.{u}) ⟶ X),
        φ.app _ ⟨pm, Subcomplex.mem_ofSimplex_obj _⟩ = ψ.app _ ⟨pm, Subcomplex.mem_ofSimplex_obj _⟩ →
          φ = ψ := fun φ ψ h => by
      ext d ⟨x, hx⟩
      obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
      change φ.app d ((P : SSet.{u}).map f.op ⟨pm, Subcomplex.mem_ofSimplex_obj _⟩) =
        ψ.app d ((P : SSet.{u}).map f.op ⟨pm, Subcomplex.mem_ofSimplex_obj _⟩)
      exact (NatTrans.naturality_apply φ _ _).trans
        ((congrArg _ h).trans (NatTrans.naturality_apply ψ _ _).symm)
    have hτL : τ.app _ pm.1 = b.app _ ((π F').app _ z) := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hστ (op ⦋0⦌)) pm
      refine h.symm.trans ?_
      change (π F).app _ (σ.app _ pm) = _
      rw [hlast]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_π w) (op ⦋0⦌)) z
    let L : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.const pm.1
    have : IsSplitMono L :=
      ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    obtain ⟨τ', hτ', hτ'b⟩ := exists_lift_of_rlp_mono hb L (SSet.const ((π F').app _ z)) τ
      (by rw [const_comp, const_comp, hτL])
    have hτ'L : τ'.app _ pm.1 = (π F').app _ z := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hτ' (op ⦋0⦌))
        (stdSimplex.obj₀Equiv.symm 0)
      rwa [NatTrans.comp_app_apply, const_app_vertex, const_app_vertex] at h
    obtain ⟨σ', hσ'P, hσ', hσ'τ⟩ := exists_lift_map w ha hb P (SSet.const z) σ
      (∂Δ[n + 1].ι ≫ τ')
      (hP _ _ (hlast.trans (congrArg ((map w).app _) (const_app_vertex z _).symm)))
      (hP _ _ (hτ'L.trans (congrArg ((π F').app _) (const_app_vertex z _).symm)))
      (by rw [Category.assoc, hτ'b, hστ])
    obtain ⟨l, hl, hlτ⟩ := hz n σ' τ' hσ'τ (by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hσ'P (op ⦋0⦌))
        ⟨pm, Subcomplex.mem_ofSimplex_obj _⟩
      exact h.trans (const_app_vertex z _))
    exact ⟨l ≫ map w, by rw [reassoc_of% hl, hσ'], by rw [Category.assoc, map_π, reassoc_of% hlτ,
      hτ'b]⟩

omit ha hb

variable {A : SSet.{u}} {h : C ⟶ D}

/-- The square of the second projections of a product. -/
theorem whiskerLeft_snd_square : A ◁ h ≫ snd A D = snd A C ≫ h :=
  whiskerLeft_snd _ _

/-- An arrow of a product with invertible first component and final second component is final
over its target. -/
theorem isFinalOver_whiskerLeft [Quasicategory A] (z : (arrowsFrom (A ◁ h)) _⦋0⦌)
    (hA : A.IsInvertibleEdge (SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        homotopy (SSet.const (X := Δ[0]) z) ≫ fst A D)))
    (hz : IsFinalOver (π h) ((map (whiskerLeft_snd_square (A := A) (h := h))).app _ z)) :
    IsFinalOver (π (A ◁ h)) z := by
  intro n σ τ hστ hlast
  let B : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let μ := map (whiskerLeft_snd_square (A := A) (h := h))
  obtain ⟨l, hl, hlτ⟩ := hz n (σ ≫ μ) (τ ≫ snd A D)
    (by rw [Category.assoc, map_π, reassoc_of% hστ]) (congrArg (μ.app _) hlast)
  let g : Δ[1] ⊗ (B : SSet.{u}) ⟶ A := lift (snd _ _) (fst _ _) ≫ homotopy σ ≫ fst A D
  have hvert : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ B.obj (op ⦋0⦌) := fun v => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (B : SSet.{u})) ≫ g =
      B.ι ≫ τ ≫ fst A D := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, ← Category.assoc]
    exact (congrArg (· ≫ fst A D) ((ι₁_homotopy σ).trans hστ)).trans (Category.assoc _ _ _)
  obtain ⟨LA, hLA, hLA₁⟩ := exists_extension_one_of_invertible B hvert g (τ ≫ fst A D) hg
    fun m v _ hv => by
      rw [map_const_last_boundary hv (hvert _)]
      refine (congrArg A.IsInvertibleEdge ?_).mpr hA
      have e : SSet.const (X := Δ[0]) z = SSet.const (boundaryVertex n (Fin.last (n + 1))) ≫ σ := by
        rw [const_comp]
        exact congrArg SSet.const hlast.symm
      refine congrArg SSet.yonedaEquiv ?_
      rw [e, homotopy_comp, Category.assoc, lift_whiskerRight_assoc, const_comp,
        ← Category.assoc, comp_lift, lift_fst, lift_snd]
      rfl
  let HA : Δ[n + 1] ⊗ Δ[1] ⟶ A := lift (snd _ _) (fst _ _) ≫ LA
  have hHA : (B.ι ▷ Δ[1]) ≫ HA = homotopy σ ≫ fst A D := by
    have : (B.ι ▷ Δ[1]) ≫ lift (snd (Δ[n + 1] : SSet.{u}) Δ[1]) (fst _ _) =
        lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ B.ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [← Category.assoc, this, Category.assoc, hLA, ← Category.assoc, comp_lift, lift_fst,
      lift_snd, lift_fst_snd, Category.id_comp]
  have hHA₁ : ι₁ ≫ HA = τ ≫ fst A D := by
    rw [← Category.assoc, comp_lift, ι₁_fst, ι₁_snd]
    exact hLA₁
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ A ⊗ D := lift HA (homotopy l)
  have hH₀ : ι₀ ≫ H = lift (ι₀ ≫ HA) (l ≫ base h) ≫ A ◁ h := by
    rw [comp_lift, lift_whiskerLeft, ι₀_homotopy]
  refine ⟨mk (lift (ι₀ ≫ HA) (l ≫ base h)) H hH₀, hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, mk_base, comp_lift]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst, ← Category.assoc]
      have : B.ι ≫ ι₀ = ι₀ ≫ B.ι ▷ Δ[1] := rfl
      rw [this, Category.assoc, hHA, ← Category.assoc, ι₀_homotopy, Category.assoc, whiskerLeft_fst,
        Category.assoc]
    · rw [lift_snd, ← Category.assoc, hl, Category.assoc, map_base, Category.assoc]
  · rw [homotopy_comp, homotopy_mk, comp_lift, hHA, ← homotopy_comp, hl, homotopy_map]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)
  · rw [← ι₁_homotopy, homotopy_mk, comp_lift, hHA₁, ι₁_homotopy, hlτ]
    exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)

end InfinityCat.arrowsFrom
