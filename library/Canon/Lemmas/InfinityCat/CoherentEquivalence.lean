import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentHomotopyCoCartesian
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.KanPairExtension

/-!
# A strictly coCartesian morphism followed by a homotopy equivalence

In a simplicial category whose mapping objects are Kan complexes, let `e : X ⟶ X'` be strictly
coCartesian for a functor `G` that is constant on edges, and let `g : X' ⟶ Y` be a homotopy
equivalence: there are a morphism `g'` back and edges of the mapping objects from the
identities to `g ≫ g'` and to `g' ≫ g`.  Then `e ≫ g` is homotopy coCartesian
(`CoherentNerve.IsStrictlyCoCartesian.isHomotopyCoCartesian_comp`): composition with `g` is a
homotopy equivalence between the mapping objects out of `Y` and out of `X'`, so it has the
relative lifting property up to homotopy, and composition with `e` is bijective on the
simplices over a given morphism.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MonoidalCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type w} [Category D]

/-- Composition with a morphism `h : P ⟶ Q`, as a map from the mapping object from `Q` to `Z`
to the mapping object from `P` to `Z`. -/
noncomputable def sPrecomp {P Q : C} (h : P ⟶ Q) (Z : C) : sHom Q Z ⟶ sHom P Z where
  app d := ↾fun y => sComp (constSimplex h d) y
  naturality d d' θ := by
    ext y
    change sComp (constSimplex h d') ((sHom Q Z).map θ y) =
      (sHom P Z).map θ (sComp (constSimplex h d) y)
    rw [sComp_map, map_constSimplex]

/-- Composition with an identity is the identity of the mapping object. -/
theorem sPrecomp_id (P Z : C) : sPrecomp (𝟙 P) Z = 𝟙 (sHom P Z) := by
  ext d y
  exact (congrArg (fun s => sComp s y) (constSimplex_id P d)).trans (sId_comp y)

/-- Composition with a composite is the composite of the compositions, in the other order. -/
theorem sPrecomp_comp {P Q R : C} (h : P ⟶ Q) (k : Q ⟶ R) (Z : C) :
    sPrecomp (h ≫ k) Z = sPrecomp k Z ≫ sPrecomp h Z := by
  ext d y
  change sComp (constSimplex (h ≫ k) d) y = sComp (constSimplex h d) (sComp (constSimplex k d) y)
  rw [← sComp_assoc, sComp_constSimplex]

/-- The homotopy of the mapping object from `Q` to `Z` given by an edge `γ` of the mapping
object from `Q` to `Q`: composition with the simplices of `γ`. -/
noncomputable def pathHomotopy {Q : C} (γ : (sHom Q Q) _⦋1⦌) (Z : C) :
    sHom Q Z ⊗ Δ[1] ⟶ sHom Q Z where
  app d := ↾fun x => sComp ((yonedaEquiv.symm γ).app d x.2) x.1
  naturality d d' θ := by
    ext x
    refine ((sComp_map θ _ _).trans ?_).symm
    exact congrArg (fun s => sComp s ((sHom Q Z).map θ x.1))
      (NatTrans.naturality_apply (yonedaEquiv.symm γ) θ x.2).symm

/-- The homotopy given by an edge `γ` starts at the composition with the origin of `γ`. -/
theorem ι₀_comp_pathHomotopy {Q : C} (γ : (sHom Q Q) _⦋1⦌) (h₀ : Q ⟶ Q)
    (hγ : (sHom Q Q).δ 1 γ = homEquiv' Q Q h₀) (Z : C) :
    ι₀ ≫ pathHomotopy γ Z = sPrecomp h₀ Z := by
  ext d y
  change sComp ((yonedaEquiv.symm γ).app d ((Δ[1] : SSet.{v}).map (d.unop.const ⦋0⦌ 0).op
    (stdSimplex.obj₀Equiv.symm 0))) y = sComp (constSimplex h₀ d) y
  rw [NatTrans.naturality_apply, InfinityCat.yonedaEquiv_symm_app_zero, hγ]
  rfl

/-- The homotopy given by an edge `γ` ends at the composition with the end of `γ`. -/
theorem ι₁_comp_pathHomotopy {Q : C} (γ : (sHom Q Q) _⦋1⦌) (h₁ : Q ⟶ Q)
    (hγ : (sHom Q Q).δ 0 γ = homEquiv' Q Q h₁) (Z : C) :
    ι₁ ≫ pathHomotopy γ Z = sPrecomp h₁ Z := by
  ext d y
  change sComp ((yonedaEquiv.symm γ).app d ((Δ[1] : SSet.{v}).map (d.unop.const ⦋0⦌ 0).op
    (stdSimplex.obj₀Equiv.symm 1))) y = sComp (constSimplex h₁ d) y
  rw [NatTrans.naturality_apply, InfinityCat.yonedaEquiv_symm_app_one, hγ]
  rfl

/-- Let `e : X ⟶ X'` be strictly coCartesian for a functor `G` that is constant on edges, in a
simplicial category whose mapping objects are Kan complexes.  Let `g : X' ⟶ Y` and
`g' : Y ⟶ X'` be morphisms, `γ₁` an edge of the mapping object from `X'` to `X'` from the
identity to `g ≫ g'`, and `γ₂` an edge of the mapping object from `Y` to `Y` from the identity
to `g' ≫ g`.  Then `e ≫ g` is homotopy coCartesian for `G`. -/
theorem IsStrictlyCoCartesian.isHomotopyCoCartesian_comp (G : C ⥤ D)
    (hG : IsConstantOnEdges G) [∀ X Y : C, KanComplex (sHom X Y)] {X X' Y : C} {e : X ⟶ X'}
    (he : IsStrictlyCoCartesian G e) (g : X' ⟶ Y) (g' : Y ⟶ X')
    (γ₁ : (sHom X' X') _⦋1⦌) (hγ₁ : (sHom X' X').δ 1 γ₁ = homEquiv' X' X' (𝟙 X'))
    (hγ₁' : (sHom X' X').δ 0 γ₁ = homEquiv' X' X' (g ≫ g'))
    (γ₂ : (sHom Y Y) _⦋1⦌) (hγ₂ : (sHom Y Y).δ 1 γ₂ = homEquiv' Y Y (𝟙 Y))
    (hγ₂' : (sHom Y Y).δ 0 γ₂ = homEquiv' Y Y (g' ≫ g)) :
    IsHomotopyCoCartesian G (e ≫ g) := by
  intro Z β K S a b₀ bS ha hb₀ hbS h0 h1
  have hGe : G.map (e ≫ g) ≫ β = G.map e ≫ (G.map g ≫ β) := by
    rw [G.map_comp, Category.assoc]
  -- the two given maps factor through composition with `e`
  obtain ⟨b₀', hb₀'o, hb₀'e⟩ := he.exists_lift (G.map g ≫ β) b₀ (fun d k => hGe ▸ hb₀ d k)
  obtain ⟨bS', hbS'o, hbS'e⟩ := he.exists_lift (G.map g ≫ β) bS (fun d x => hGe ▸ hbS d x)
  have h0' : ι₀ ≫ bS' = S.ι ≫ b₀' := by
    ext d s
    exact he.eq_of_sComp_eq (hbS'o d (ι₀.app d s)) (hb₀'o d (S.ι.app d s))
      ((hbS'e d _).trans ((congrArg (fun φ : (S : SSet.{v}) ⟶ sHom X Z => φ.app d s) h0).trans
        (hb₀'e d _).symm))
  have h1' : ι₁ ≫ bS' = a ≫ sPrecomp g Z := by
    ext d s
    exact he.eq_of_sComp_eq (hbS'o d (ι₁.app d s)) ((over_constSimplex G g d).sComp (ha d s))
      ((hbS'e d _).trans ((h1 d s).trans
        ((congrArg (fun t => sComp t (a.app d s)) (sComp_constSimplex e g d).symm).trans
          (sComp_assoc _ _ _))))
  -- composition with `g` is a homotopy equivalence
  obtain ⟨y, b', hy, hb0, hbS2, hb1⟩ := InfinityCat.exists_extension_of_homotopyEquiv
    (sPrecomp g Z) (sPrecomp g' Z)
    (pathHomotopy γ₂ Z) ((ι₀_comp_pathHomotopy γ₂ _ hγ₂ Z).trans (sPrecomp_id Y Z))
    ((ι₁_comp_pathHomotopy γ₂ _ hγ₂' Z).trans (sPrecomp_comp g' g Z))
    (pathHomotopy γ₁ Z) ((ι₀_comp_pathHomotopy γ₁ _ hγ₁ Z).trans (sPrecomp_id X' Z))
    ((ι₁_comp_pathHomotopy γ₁ _ hγ₁' Z).trans (sPrecomp_comp g g' Z))
    S a b₀' bS' h0' h1'
  have hg'g : G.map g' ≫ G.map g = 𝟙 _ := by
    have h := hG γ₂
    rw [hγ₂, hγ₂', Equiv.symm_apply_apply, Equiv.symm_apply_apply, G.map_id, G.map_comp] at h
    exact h.symm
  have hv : ∀ v : K _⦋0⦌, G.map ((homEquiv' Y Z).symm (y.app _ v)) = β := by
    intro v
    have h := hG (yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ b'))
    rw [InfinityCat.δ_one_component, InfinityCat.δ_zero_component, hb0, hb1] at h
    have h2 : G.map ((homEquiv' X' Z).symm (b₀'.app _ v)) = G.map g ≫ β :=
      (over_zero_iff G _ _).1 (hb₀'o _ v)
    have h3 : (homEquiv' X' Z).symm ((y ≫ sPrecomp g Z).app _ v) =
        g ≫ (homEquiv' Y Z).symm (y.app _ v) := by
      apply (homEquiv' X' Z).injective
      rw [Equiv.apply_symm_apply, homEquiv'_comp, Equiv.apply_symm_apply, ← constSimplex_zero]
      rfl
    rw [h2, h3, G.map_comp] at h
    have h4 := congrArg (fun φ => G.map g' ≫ φ) h
    simp only [← Category.assoc, hg'g, Category.id_comp] at h4
    exact h4.symm
  refine ⟨y, b' ≫ sPrecomp e Z, fun d k => (over_iff_vertices G β _).2 fun i =>
    (over_zero_iff G β _).2 ?_, hy, ?_, ?_, fun d k => ?_⟩
  · rw [← NatTrans.naturality_apply y]
    exact hv _
  · ext d k
    exact (congrArg (fun t => sComp (constSimplex e d) t)
      (congrArg (fun φ : K ⟶ sHom X' Z => φ.app d k) hb0)).trans (hb₀'e d k)
  · ext d x
    exact (congrArg (fun t => sComp (constSimplex e d) t)
      (congrArg (fun φ : (S : SSet.{v}) ⊗ Δ[1] ⟶ sHom X' Z => φ.app d x) hbS2)).trans
        (hbS'e d x)
  · exact (congrArg (fun t => sComp (constSimplex e d) t)
      (congrArg (fun φ : K ⟶ sHom X' Z => φ.app d k) hb1)).trans
        ((sComp_assoc _ _ _).symm.trans
          (congrArg (fun t => sComp t (y.app d k)) (sComp_constSimplex e g d)))

end CoherentNerve
