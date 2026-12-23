import Canon.Lemmas.InfinityCat.ArrowFamily

/-!
# Comparing two cylinders with one start

Let `G` and `G'` be cylinders to the nerve of a category with one start, and let every vertex `z`
have an edge `l z` to a vertex `c z` over which the component of `G` is invertible.  Then the
morphism between the ends of the cylinders at `c z` that carries `G` to `G'` is unique, and it
propagates to a natural family at all vertices as soon as morphisms into the end of `G'` at a
vertex are detected by the component of `G` and by the edge to the chosen vertex.

## Main results

* `InfinityCat.exists_comparisonFamily`, `InfinityCat.exists_comparisonSquare`: the natural
  family and its square.
* `InfinityCat.componentHom_induction`, `InfinityCat.homEquiv_comp_eqToHom_of_edge_eq`: morphisms read on the
  underlying simplices of the edges.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {D : Type (max v w)} [Category.{v} D] {Z : SSet.{max v w}}

/-- The morphism of a map to a nerve at an edge. -/
def edgeHom (φ : Z ⟶ nerve D) {x y : Z _⦋0⦌} (e : Edge x y) :
    nerveEquiv (φ.app _ x) ⟶ nerveEquiv (φ.app _ y) :=
  nerve.homEquiv (e.map φ)

/-- The component of a cylinder in a nerve at a vertex, as a morphism. -/
def componentHom (G : Z ⊗ Δ[1] ⟶ nerve D) (z : Z _⦋0⦌) :
    nerveEquiv ((ι₀ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G).app _ z) :=
  nerve.homEquiv (homotopyEdge G z)

/-- A property of the morphism of a simplex holds for the morphism of an edge on it. -/
theorem homEquiv_induction {P : ∀ {X Y : D}, (X ⟶ Y) → Prop}
    {x y : (nerve D : SSet.{max v w}) _⦋0⦌} (ε : Edge x y) (b : (nerve D : SSet.{max v w}) _⦋1⦌)
    (hb : ε.edge = b) (h : P (ComposableArrows.hom b)) : P (nerve.homEquiv ε) := by
  obtain ⟨ε, hx, hy⟩ := ε
  subst hx hy hb
  exact cast (congrArg (fun g => P g) ((Category.id_comp _).trans (Category.comp_id _)).symm) h

/-- The morphisms of two edges on one simplex agree. -/
theorem homEquiv_comp_eqToHom_of_edge_eq {x y x' y' : (nerve D : SSet.{max v w}) _⦋0⦌} (ε : Edge x y)
    (ε' : Edge x' y') (hx : x = x') (hy : y = y') (h : ε.edge = ε'.edge) :
    nerve.homEquiv ε ≫ eqToHom (congrArg nerveEquiv hy) =
      eqToHom (congrArg nerveEquiv hx) ≫ nerve.homEquiv ε' := by
  subst hx hy
  obtain rfl : ε = ε' := Edge.ext h
  simp

/-- A property of the morphism of the simplex of a component holds for the component. -/
theorem componentHom_induction {P : ∀ {X Y : D}, (X ⟶ Y) → Prop} (G : Z ⊗ Δ[1] ⟶ nerve D)
    (z : Z _⦋0⦌) (b : (nerve D : SSet.{max v w}) _⦋1⦌)
    (hb : G.app _ (Z.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{max v w}))) = b)
    (h : P (ComposableArrows.hom b)) : P (componentHom G z) :=
  homEquiv_induction (homotopyEdge G z) b hb h

/-- A property of the morphism of the image of an edge holds for the morphism of a map on it. -/
theorem edgeHom_induction {P : ∀ {X Y : D}, (X ⟶ Y) → Prop} (φ : Z ⟶ nerve D) {x y : Z _⦋0⦌}
    (e : Edge x y) (b : (nerve D : SSet.{max v w}) _⦋1⦌) (hb : φ.app _ e.edge = b)
    (h : P (ComposableArrows.hom b)) : P (edgeHom φ e) :=
  homEquiv_induction (e.map φ) b hb h

/-- The components of a cylinder are natural. -/
theorem componentHom_naturality (G : Z ⊗ Δ[1] ⟶ nerve D) {x y : Z _⦋0⦌} (e : Edge x y) :
    edgeHom (ι₀ ≫ G) e ≫ componentHom G y = componentHom G x ≫ edgeHom (ι₁ ≫ G) e :=
  homEquiv_map_comp_homotopyEdge G e

variable {G G' : Z ⊗ Δ[1] ⟶ nerve D} (h : ι₀ ≫ G' = ι₀ ≫ G)

/-- The identification of the starts. -/
abbrev startEqHom (z : Z _⦋0⦌) : nerveEquiv ((ι₀ ≫ G).app _ z) ⟶ nerveEquiv ((ι₀ ≫ G').app _ z) :=
  eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ z)) h.symm)

theorem edgeHom_startEqHom {x y : Z _⦋0⦌} (e : Edge x y) :
    edgeHom (ι₀ ≫ G) e ≫ startEqHom h y = startEqHom h x ≫ edgeHom (ι₀ ≫ G') e := by
  have : ∀ (φ φ' : Z ⟶ nerve D) (h : φ' = φ), edgeHom φ e ≫
      eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ y)) h.symm) =
        eqToHom (congrArg (fun φ : Z ⟶ nerve D => nerveEquiv (φ.app _ x)) h.symm) ≫
          edgeHom φ' e := by
    rintro φ _ rfl
    simp
  exact this _ _ h

variable (c : Z _⦋0⦌ → Z _⦋0⦌) (l : ∀ z, Edge z (c z))

/-- **Comparison of cylinders.**  There is a natural family of morphisms between the ends of two
cylinders with one start that carries the one to the other, and it is the only one compatible with
the morphisms at the chosen vertices. -/
theorem exists_comparisonFamily
    (hsq : ∀ {z z' : Z _⦋0⦌} (e : Edge z z'), ∃ e' : Edge (c z) (c z'), ∀ φ : Z ⟶ nerve D,
      edgeHom φ e ≫ edgeHom φ (l z') = edgeHom φ (l z) ≫ edgeHom φ e')
    (hc : ∀ z, IsIso (componentHom G (c z)))
    (hor : ∀ z, IsIso (componentHom G z) ∨ IsIso (edgeHom (ι₁ ≫ G') (l z)))
    (hext : ∀ z z' (g g' : nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z')),
      componentHom G z ≫ g = componentHom G z ≫ g' →
        g ≫ edgeHom (ι₁ ≫ G') (l z') = g' ≫ edgeHom (ι₁ ≫ G') (l z') → g = g') :
    ∃ ψ : ∀ z, nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z),
      (∀ {z z' : Z _⦋0⦌} (e : Edge z z'),
        edgeHom (ι₁ ≫ G) e ≫ ψ z' = ψ z ≫ edgeHom (ι₁ ≫ G') e) ∧
      (∀ z, componentHom G z ≫ ψ z = startEqHom h z ≫ componentHom G' z) ∧
      ∀ z (g : nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z))
        (K : nerveEquiv ((ι₁ ≫ G).app _ (c z)) ⟶ nerveEquiv ((ι₁ ≫ G').app _ (c z))),
        componentHom G z ≫ g = startEqHom h z ≫ componentHom G' z →
        componentHom G (c z) ≫ K = startEqHom h (c z) ≫ componentHom G' (c z) →
        g ≫ edgeHom (ι₁ ≫ G') (l z) = edgeHom (ι₁ ≫ G) (l z) ≫ K → g = ψ z := by
  have nat : ∀ {x y : Z _⦋0⦌} (e : Edge x y) (gx) (gy),
      componentHom G x ≫ gx = startEqHom h x ≫ componentHom G' x →
      componentHom G y ≫ gy = startEqHom h y ≫ componentHom G' y →
      componentHom G x ≫ edgeHom (ι₁ ≫ G) e ≫ gy =
        componentHom G x ≫ gx ≫ edgeHom (ι₁ ≫ G') e := fun {x y} e gx gy hx hy => by
    rw [← Category.assoc, ← componentHom_naturality G e, Category.assoc, hy, ← Category.assoc,
      edgeHom_startEqHom, Category.assoc, componentHom_naturality G' e, ← Category.assoc, ← hx,
      Category.assoc]
  let K : ∀ z, nerveEquiv ((ι₁ ≫ G).app _ (c z)) ⟶ nerveEquiv ((ι₁ ≫ G').app _ (c z)) :=
    fun z => have := hc z; inv (componentHom G (c z)) ≫ startEqHom h (c z) ≫ componentHom G' (c z)
  have hK : ∀ z, componentHom G (c z) ≫ K z = startEqHom h (c z) ≫ componentHom G' (c z) :=
    fun z => have := hc z; IsIso.hom_inv_id_assoc _ _
  have hR : ∀ z, ∃ g : nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z),
      componentHom G z ≫ g = startEqHom h z ≫ componentHom G' z ∧
        g ≫ edgeHom (ι₁ ≫ G') (l z) = edgeHom (ι₁ ≫ G) (l z) ≫ K z := fun z => by
    rcases hor z with hz | hz
    · refine ⟨inv (componentHom G z) ≫ startEqHom h z ≫ componentHom G' z,
        IsIso.hom_inv_id_assoc _ _, ?_⟩
      rw [← cancel_epi (componentHom G z), nat (l z) _ (K z) (IsIso.hom_inv_id_assoc _ _) (hK z)]
    · refine ⟨(edgeHom (ι₁ ≫ G) (l z) ≫ K z) ≫ inv (edgeHom (ι₁ ≫ G') (l z)), ?_,
        by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩
      rw [← cancel_mono (edgeHom (ι₁ ≫ G') (l z))]
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Category.assoc,
        ← componentHom_naturality G (l z), Category.assoc, hK z, ← Category.assoc,
        edgeHom_startEqHom, Category.assoc, componentHom_naturality G' (l z), ← Category.assoc]
  choose ψ hψ₁ hψ₂ using hR
  refine ⟨ψ, fun {z z'} e => hext z z' _ _ (nat e _ _ (hψ₁ z) (hψ₁ z')) ?_, hψ₁,
    fun z g K' hg hK' hgK => hext z z _ _ (hg.trans (hψ₁ z).symm) ?_⟩
  · obtain ⟨e', he'⟩ := hsq e
    have hKK : edgeHom (ι₁ ≫ G) e' ≫ K z' = K z ≫ edgeHom (ι₁ ≫ G') e' := by
      have := hc z
      rw [← cancel_epi (componentHom G (c z))]
      exact nat e' _ _ (hK z) (hK z')
    rw [Category.assoc, hψ₂ z', ← Category.assoc, he' (ι₁ ≫ G), Category.assoc, hKK,
      Category.assoc (ψ z), he' (ι₁ ≫ G'), ← Category.assoc (ψ z), hψ₂ z]
    exact (Category.assoc _ _ _).symm
  · have := hc z
    obtain rfl : K' = K z := by rw [← cancel_epi (componentHom G (c z)), hK', hK]
    rw [hgK, hψ₂]

include h in
/-- **Comparison squares.**  The natural family gives a square of maps to the nerve between the two
cylinders, constant over any part that carries its chosen edges and on which they agree. -/
theorem exists_comparisonSquare
    (hsq : ∀ {z z' : Z _⦋0⦌} (e : Edge z z'), ∃ e' : Edge (c z) (c z'), ∀ φ : Z ⟶ nerve D,
      edgeHom φ e ≫ edgeHom φ (l z') = edgeHom φ (l z) ≫ edgeHom φ e')
    (hc : ∀ z, IsIso (componentHom G (c z)))
    (hor : ∀ z, IsIso (componentHom G z) ∨ IsIso (edgeHom (ι₁ ≫ G') (l z)))
    (hext : ∀ z z' (g g' : nerveEquiv ((ι₁ ≫ G).app _ z) ⟶ nerveEquiv ((ι₁ ≫ G').app _ z')),
      componentHom G z ≫ g = componentHom G z ≫ g' →
        g ≫ edgeHom (ι₁ ≫ G') (l z') = g' ≫ edgeHom (ι₁ ≫ G') (l z') → g = g') :
    ∃ v : (Z ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D,
      ι₀ ≫ v = fst Z Δ[1] ≫ ι₀ ≫ G ∧ (ι₀ ▷ Δ[1]) ≫ v = G ∧ (ι₁ ▷ Δ[1]) ≫ v = G' ∧
      ∀ {Z' : SSet.{max v w}} (j : Z' ⟶ Z), (j ▷ Δ[1]) ≫ G' = (j ▷ Δ[1]) ≫ G →
        (∀ x, ∃ y, ∃ a : Z' _⦋1⦌, j.app _ y = c (j.app _ x) ∧
          j.app _ a = (l (j.app _ x)).edge) →
        ((j ▷ Δ[1]) ▷ Δ[1]) ≫ v = (fst Z' Δ[1] ▷ Δ[1]) ≫ (j ▷ Δ[1]) ≫ G := by
  obtain ⟨ψ, hψ, hψG, huniq⟩ := exists_comparisonFamily h c l hsq hc hor hext
  obtain ⟨v, hv₀, hvG, hvG', hvj⟩ := exists_arrowFamilySquare G G' h ψ hψ hψG
  refine ⟨v, hv₀, hvG, hvG', fun {Z'} j hj hl => hvj j hj fun x => ?_⟩
  have hj₁ : j ≫ ι₁ ≫ G' = j ≫ ι₁ ≫ G := by rw [← ι₁_comp_assoc, hj, ι₁_comp_assoc]
  have hend : ∀ z : Z _⦋0⦌, (∃ y, j.app _ y = z) → (ι₁ ≫ G).app _ z = (ι₁ ≫ G').app _ z := by
    rintro _ ⟨y, rfl⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj₁ (op ⦋0⦌)) y).symm
  have hcomp : ∀ z : Z _⦋0⦌, ∀ hz : ∃ y, j.app _ y = z, componentHom G z ≫
      eqToHom (congrArg nerveEquiv (hend z hz)) = startEqHom h z ≫ componentHom G' z := by
    rintro _ ⟨y, rfl⟩
    refine homEquiv_comp_eqToHom_of_edge_eq _ _
      (congrArg (fun φ : Z ⟶ nerve D => φ.app _ (j.app _ y)) h.symm) (hend _ ⟨y, rfl⟩) ?_
    show G.app _ (Z.σ 0 (j.app _ y), _) = G'.app _ (Z.σ 0 (j.app _ y), _)
    rw [← σ_naturality_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj (op ⦋1⦌))
      ((Z'.σ 0 y, yonedaEquiv (𝟙 _)) : (Z' ⊗ Δ[1] : SSet.{max v w}) _⦋1⦌)).symm
  obtain ⟨y, a, hy, ha⟩ := hl x
  have he := huniq (j.app _ x) (eqToHom (congrArg nerveEquiv (hend _ ⟨x, rfl⟩)))
    (eqToHom (congrArg nerveEquiv (hend _ ⟨y, hy⟩))) (hcomp _ ⟨x, rfl⟩) (hcomp _ ⟨y, hy⟩)
    (homEquiv_comp_eqToHom_of_edge_eq _ _ (hend _ ⟨x, rfl⟩) (hend _ ⟨y, hy⟩) (by
      show (ι₁ ≫ G).app _ (l _).edge = (ι₁ ≫ G').app _ (l _).edge
      rw [← ha]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hj₁ (op ⦋1⦌)) a).symm)).symm
  rw [← he]
  exact eqToHom_heq_id_dom _ _ _

end InfinityCat
