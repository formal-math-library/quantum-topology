import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.UnderObjects
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing

/-!
# Coproducts recognised along a left fibration

Let `π : L ⟶ T` be a left fibration, let `x` be a strongly initial vertex of `L`, and let a map
`q : E ⟶ T` with maps `r i : E ⟶ L` over `T` be a fibre product over `T` of copies of `π`.  If
`y` is a strongly initial vertex of `E`, then `q y` is the coproduct of copies of `π x`: edges
from `x` to the vertices `r i y` give a colimit cocone.  Indeed, cylinders from `π x` lift to
cylinders from `x`; their ends give a map to `E`, which extends, and cylinders from `x` extend
over its extension.

## Main results

* `InfinityCat.DiscreteShape.hom_ext`, `exists_desc`: maps out of cylinders on a discrete shape.
* `InfinityCat.isColimitCocone_of_fibreProduct`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace DiscreteShape

variable {ι : Type u} {T Z : SSet.{u}}

/-- The component of `i` of a product with a discrete shape. -/
noncomputable def incl (i : ι) (Z : SSet.{u}) : Z ⟶ nerve (Discrete ι) ⊗ Z :=
  lift (SSet.const (nerveEquiv.symm (Discrete.mk i))) (𝟙 Z)

/-- The index of a simplex of a discrete shape. -/
def index {d : SimplexCategoryᵒᵖ} (s : (nerve (Discrete ι)).obj d) : ι :=
  (s.obj 0).as

/-- The index of a face of a simplex is that of the simplex. -/
theorem index_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (nerve (Discrete ι)).obj d) :
    index ((nerve (Discrete ι)).map θ s) = index s :=
  (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le _)))).symm

/-- Every simplex of a discrete shape is constant. -/
theorem eq_const_index {d : SimplexCategoryᵒᵖ} (s : (nerve (Discrete ι)).obj d) :
    s = (nerve (Discrete ι)).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (nerveEquiv.symm (Discrete.mk (index s))) := by
  refine Functor.hext (fun a => Discrete.ext ?_) fun a b g => ?_
  · exact (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le a)))).symm
  · exact Subsingleton.helim (congrArg₂ (fun x y : Discrete ι => x ⟶ y)
      (Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le a)))).symm)
      (Discrete.ext (Discrete.eq_of_hom (s.map (homOfLE (Fin.zero_le b)))).symm)) _ _

/-- Maps out of a product with a discrete shape are determined by their components. -/
theorem hom_ext {f g : nerve (Discrete ι) ⊗ Z ⟶ T} (h : ∀ i, incl i Z ≫ f = incl i Z ≫ g) :
    f = g := by
  ext d ⟨s, z⟩
  rw [eq_const_index s]
  exact congrArg (fun φ : Z ⟶ T => φ.app d z) (h (index s))

/-- Maps out of a cylinder on a product with a discrete shape are determined by their
components. -/
theorem cylinder_hom_ext {W : SSet.{u}} {f g : (nerve (Discrete ι) ⊗ Z) ⊗ W ⟶ T}
    (h : ∀ i, incl i Z ▷ W ≫ f = incl i Z ▷ W ≫ g) : f = g := by
  ext d ⟨⟨s, z⟩, w⟩
  rw [eq_const_index s]
  exact congrArg (fun φ : Z ⊗ W ⟶ T => φ.app d (z, w)) (h (index s))

/-- Components glue to a map out of a cylinder on a product with a discrete shape. -/
theorem exists_desc {W : SSet.{u}} (f : ι → (Z ⊗ W ⟶ T)) :
    ∃ g : (nerve (Discrete ι) ⊗ Z) ⊗ W ⟶ T, ∀ i, incl i Z ▷ W ≫ g = f i := by
  refine ⟨{ app := fun d => ↾fun x : ((nerve (Discrete ι) ⊗ Z) ⊗ W).obj d =>
              (f (index x.1.1)).app d (show (Z ⊗ W : SSet.{u}).obj d from (x.1.2, x.2))
            naturality := fun d d' θ => ?_ }, fun i => ?_⟩
  · ext ⟨⟨s, z⟩, w⟩
    change (f (index ((nerve (Discrete ι)).map θ s))).app d'
      ((Z ⊗ W : SSet.{u}).map θ (z, w)) = _
    rw [index_map]
    exact NatTrans.naturality_apply (f (index s)) θ
      (show (Z ⊗ W : SSet.{u}).obj d from (z, w))
  · ext d ⟨z, w⟩
    rfl

/-- The component of a cylinder on the shape at its end `0`. -/
theorem intervalZero_incl (i : ι) : intervalZero ≫ incl i Δ[1] =
    SSet.const (nerveEquiv.symm (Discrete.mk i)) ≫ ι₀ := by
  rw [const_comp]
  ext d z <;> rfl

/-- The component of a cylinder on the shape at its end `1`. -/
theorem intervalOne_incl (i : ι) : intervalOne ≫ incl i Δ[1] =
    SSet.const (nerveEquiv.symm (Discrete.mk i)) ≫ ι₁ := by
  rw [const_comp]
  ext d z <;> rfl

end DiscreteShape

open DiscreteShape

variable {ι : Type u} {T L E : SSet.{u}} {π : L ⟶ T} {q : E ⟶ T} {r : ι → (E ⟶ L)}

/-- The vertex of a cocone in the slice, as a map from the point. -/
theorem const_coconeVertex {K C : SSet.{u}} (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
    (hx : ι₁ ≫ h = SSet.const x) :
    (SSet.const (altSlice.coconeVertex h x hx) : Δ[0] ⟶ altSlice (ι₀ ≫ h)) =
      altSlice.lift (fst K Δ[0] ▷ Δ[1] ≫ h) (SSet.const x) (by rw [ι₀_comp_assoc])
        (by rw [ι₁_comp_assoc, hx, comp_const, comp_const]) := by
  ext d z
  refine altSlice.obj_ext ?_ ?_
  · change ((K ◁ SSet.stdSimplex.map _) ▷ Δ[1]) ≫ (fst K Δ[0] ▷ Δ[1]) ≫ h =
      ((K ◁ _) ▷ Δ[1]) ≫ (fst K Δ[0] ▷ Δ[1]) ≫ h
    simp only [← comp_whiskerRight_assoc, whiskerLeft_fst]
  · change SSet.stdSimplex.map _ ≫ SSet.const x = _ ≫ SSet.const x
    rw [comp_const, comp_const]

/-- **The criterion.**  If the edges `e i` run from a strongly initial vertex `x` of `L` to the
components `r i y` of a strongly initial vertex `y` of a fibre product `E` over `T` of copies of
the left fibration `π`, their images form a colimit cocone with vertex `q y`. -/
theorem isColimitCocone_of_fibreProduct (hπ : leftFibrations π) (hr : ∀ i, r i ≫ π = q)
    (hE : ∀ {Z : SSet.{u}} (z : Z ⟶ T) (w : ι → (Z ⟶ L)), (∀ i, w i ≫ π = z) →
      ∃! e : Z ⟶ E, e ≫ q = z ∧ ∀ i, e ≫ r i = w i)
    {x : L _⦋0⦌} (hx : IsStronglyInitial x) {y : E _⦋0⦌} (hy : IsStronglyInitial y)
    (e : ι → (Δ[1] ⟶ L)) (he₀ : ∀ i, intervalZero ≫ e i = SSet.const x)
    (he₁ : ∀ i, intervalOne ≫ e i = SSet.const ((r i).app _ y))
    (h : nerve (Discrete ι) ⊗ Δ[1] ⟶ T) (hh : ∀ i, incl i Δ[1] ≫ h = e i ≫ π) :
    IsColimitCocone h (q.app _ y) := by
  have hπr : ∀ i, π.app _ ((r i).app _ y) = q.app _ y := fun i =>
    congrArg (fun φ : E ⟶ T => φ.app _ y) (hr i)
  have hends := fun i : ι => And.intro (intervalZero_incl i) (intervalOne_incl i)
  have h₀ : ∀ i, SSet.const (nerveEquiv.symm (Discrete.mk i)) ≫ ι₀ ≫ h =
      (SSet.const (π.app _ x) : Δ[0] ⟶ T) := fun i => by
    rw [← Category.assoc, ← (hends i).1, Category.assoc, hh, ← Category.assoc, he₀, const_comp]
  have h₁ : ι₁ ≫ h = SSet.const (q.app _ y) := by
    ext d s
    rw [eq_const_index s]
    have := congrArg (· ≫ h) (hends (index s)).2
    simp only [Category.assoc, hh] at this
    rw [← Category.assoc, he₁, const_comp, hπr] at this
    exact (congrArg (fun φ : Δ[0] ⟶ T => φ.app d
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) this).symm
  refine ⟨h₁, fun n σ hσ => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  let S : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let b : Δ[0] ⟶ (S : SSet.{u}) := SSet.const (boundaryVertex n 0)
  have : Mono b := SplitMono.mono ⟨SSet.stdSimplex.isTerminalObj₀.from _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  -- the boundary starts at the cocone
  have hσ' := (SSet.const_comp (X := Δ[0]) (boundaryVertex n 0) (altSlice.lift G v hG₀ hG₁)).trans
    (congrArg SSet.const hσ)
  rw [const_coconeVertex h _ h₁, altSlice.comp_lift] at hσ'
  obtain ⟨hbG, hbv⟩ := altSlice.eq_of_lift_eq hσ'
  -- the components of the boundary, lifted from `x`
  let Gc : ι → ((S : SSet.{u}) ⊗ Δ[1] ⟶ T) := fun i => incl i (S : SSet.{u}) ▷ Δ[1] ≫ G
  have hGc₀ : ∀ i, ι₀ ≫ Gc i = SSet.const (π.app _ x) := fun i => by
    rw [ι₀_comp_assoc, hG₀, incl, lift_fst_assoc]
    ext d z
    exact congrArg (fun φ : Δ[0] ⟶ T => φ.app d
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) (h₀ i)
  have hGc₁ : ∀ i, ι₁ ≫ Gc i = v := fun i => by
    rw [ι₁_comp_assoc, hG₁, incl, lift_snd_assoc, Category.id_comp]
  have hGcb : ∀ i, b ▷ Δ[1] ≫ Gc i = snd _ _ ≫ e i ≫ π := fun i => by
    rw [← hh i, ← comp_whiskerRight_assoc]
    have : b ≫ incl i (S : SSet.{u}) = incl i Δ[0] ≫ (nerve (Discrete ι) ◁ b) := by
      ext d z <;> rfl
    rw [this, comp_whiskerRight_assoc]
    refine (congrArg (incl i Δ[0] ▷ Δ[1] ≫ ·) hbG).trans ?_
    rw [← comp_whiskerRight_assoc]
    ext d ⟨z, t⟩
    rfl
  choose Ĝ hĜπ hĜb hĜ₀ using fun i => hπ.exists_homotopy_lift b (Gc i) (snd _ _ ≫ e i)
    (SSet.const x) (by rw [Category.assoc, hGcb]) (by rw [const_comp, hGc₀])
    (by
      rw [comp_const, ← Category.assoc, ← he₀ i]
      refine congrArg (· ≫ e i) ?_
      ext d z
      rfl)
  -- their ends in the fibre product
  obtain ⟨t, ⟨htq, htr⟩, -⟩ := hE v (fun i => ι₁ ≫ Ĝ i) fun i => by
    rw [Category.assoc, hĜπ, hGc₁]
  have hty : b ≫ t = SSet.const y := by
    obtain ⟨t₀, -, hu⟩ := hE (SSet.const (q.app _ y) : Δ[0] ⟶ T)
      (fun i => SSet.const ((r i).app _ y)) fun i => by rw [const_comp, hπr]
    refine (hu _ ⟨?_, fun i => ?_⟩).trans (hu _ ⟨const_comp _ _, fun i => const_comp _ _⟩).symm
    · rw [Category.assoc, htq, hbv]
    · rw [Category.assoc, htr, ← ι₁_comp_assoc, hĜb, ← Category.assoc, ← he₁ i]
      refine congrArg (· ≫ e i) ?_
      ext d z
      rfl
  obtain ⟨τ, hτ⟩ := hy n t (by
    have := congrArg (fun φ : Δ[0] ⟶ E => φ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hty
    simpa [b] using this)
  -- cylinders from `x` over the filler
  choose F hF₀ hF₁ hFS using fun i => hx.exists_extension_ends (S := S) (Ĝ i)
    (SSet.const x) (τ ≫ r i) (by rw [hĜ₀, comp_const])
    (by rw [← Category.assoc, hτ, htr])
    fun _ _ _ => by simp
  obtain ⟨G', hG'⟩ := DiscreteShape.exists_desc fun i => F i ≫ π
  refine ⟨altSlice.lift G' (τ ≫ q) (DiscreteShape.hom_ext fun i => ?_) (DiscreteShape.hom_ext fun i => ?_), ?_⟩
  · rw [← ι₀_comp_assoc, hG', ← Category.assoc, hF₀, const_comp, incl, lift_fst_assoc]
    ext d z
    exact (congrArg (fun φ : Δ[0] ⟶ T => φ.app d
      (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0))) (h₀ i)).symm
  · rw [← ι₁_comp_assoc, hG', ← Category.assoc, hF₁, Category.assoc, hr, incl,
      lift_snd_assoc, Category.id_comp]
  · rw [altSlice.comp_lift]
    congr 1
    · refine DiscreteShape.cylinder_hom_ext fun i => ?_
      have : incl i (S : SSet.{u}) ≫ (nerve (Discrete ι) ◁ S.ι) = S.ι ≫ incl i Δ[n + 1] := by
        ext d z <;> rfl
      rw [← comp_whiskerRight_assoc, this, comp_whiskerRight_assoc, hG', ← Category.assoc, hFS,
        hĜπ]
    · rw [← Category.assoc, hτ, htq]

end InfinityCat
