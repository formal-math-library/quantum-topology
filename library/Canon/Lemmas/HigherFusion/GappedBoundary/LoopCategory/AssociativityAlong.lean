/-
Associativity of composition along an object on grids of double loops.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopPullback

/-!
# Associativity along an object

For a product of the cells of grids that is unital and interchanges with composition along the
identity, the associativity of composition of three cells along the object passes to isomorphic
grids and to composites along the identity, and holds where the first or the last cell is an
identity.

* `HigherFusion.AssociatesAlong`: associativity at a row of a grid three long along the object.
* `HigherFusion.associatesAlong_composite`: it passes to composites along the identity.
* `HigherFusion.associatesAlong_of_last_unit`, `associatesAlong_of_first_unit`: degenerate grids.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory BraidedCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Algebra

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Associativity of comparisons, moved along equalities of their objects. -/
theorem assoc_transport {a b c ab bc t a' b' c' ab' bc' t' : B} (pa : a = a') (pb : b = b')
    (pc : c = c') (pab : ab = ab') (pbc : bc = bc') (pt : t = t') {h₂ : b' ⊗ c' ⟶ bc'}
    {k₂ : a' ⊗ bc' ⟶ t'} {h₁ : a' ⊗ b' ⟶ ab'} {k₁ : ab' ⊗ c' ⟶ t'}
    {g₂ : b ⊗ c ⟶ bc} {l₂ : a ⊗ bc ⟶ t} {g₁ : a ⊗ b ⟶ ab} {l₁ : ab ⊗ c ⟶ t}
    (eg₂ : g₂ = (eqToHom pb ⊗ₘ eqToHom pc) ≫ h₂ ≫ eqToHom pbc.symm)
    (el₂ : l₂ = (eqToHom pa ⊗ₘ eqToHom pbc) ≫ k₂ ≫ eqToHom pt.symm)
    (eg₁ : g₁ = (eqToHom pa ⊗ₘ eqToHom pb) ≫ h₁ ≫ eqToHom pab.symm)
    (el₁ : l₁ = (eqToHom pab ⊗ₘ eqToHom pc) ≫ k₁ ≫ eqToHom pt.symm) :
    ((α_ a b c).hom ≫ a ◁ g₂ ≫ l₂ = g₁ ▷ c ≫ l₁) ↔
      (α_ a' b' c').hom ≫ a' ◁ h₂ ≫ k₂ = h₁ ▷ c' ≫ k₁ := by
  subst pa pb pc pab pbc pt
  simp [eg₂, el₂, eg₁, el₁]

/-- Associativity of natural comparisons passes along isomorphisms. -/
theorem assoc_of_natural {a b c ab bc t a' b' c' ab' bc' t' : B} (fa : a ⟶ a') (fb : b ⟶ b')
    (fc : c ⟶ c') (fab : ab ⟶ ab') (fbc : bc ⟶ bc') (ft : t ⟶ t') [IsIso fa] [IsIso fb]
    [IsIso fc] {h₂ : b ⊗ c ⟶ bc} {k₂ : a ⊗ bc ⟶ t} {h₁ : a ⊗ b ⟶ ab} {k₁ : ab ⊗ c ⟶ t}
    {g₂ : b' ⊗ c' ⟶ bc'} {l₂ : a' ⊗ bc' ⟶ t'} {g₁ : a' ⊗ b' ⟶ ab'} {l₁ : ab' ⊗ c' ⟶ t'}
    (e₂ : (fb ⊗ₘ fc) ≫ g₂ = h₂ ≫ fbc) (e₂' : (fa ⊗ₘ fbc) ≫ l₂ = k₂ ≫ ft)
    (e₁ : (fa ⊗ₘ fb) ≫ g₁ = h₁ ≫ fab) (e₁' : (fab ⊗ₘ fc) ≫ l₁ = k₁ ≫ ft)
    (h : (α_ a b c).hom ≫ a ◁ h₂ ≫ k₂ = h₁ ▷ c ≫ k₁) :
    (α_ a' b' c').hom ≫ a' ◁ g₂ ≫ l₂ = g₁ ▷ c' ≫ l₁ := by
  have d : (fa ⊗ₘ (fb ⊗ₘ fc)) ≫ a' ◁ g₂ ≫ l₂ = a ◁ h₂ ≫ k₂ ≫ ft := by
    rw [← id_tensorHom a', tensorHom_comp_tensorHom_assoc, Category.comp_id, e₂,
      ← Category.id_comp fa, ← tensorHom_comp_tensorHom_assoc, id_tensorHom, e₂']
  have d' : ((fa ⊗ₘ fb) ⊗ₘ fc) ≫ g₁ ▷ c' ≫ l₁ = h₁ ▷ c ≫ k₁ ≫ ft := by
    rw [← tensorHom_id g₁, tensorHom_comp_tensorHom_assoc, Category.comp_id, e₁,
      ← Category.id_comp fc, ← tensorHom_comp_tensorHom_assoc, tensorHom_id, e₁']
  rw [← cancel_epi ((fa ⊗ₘ fb) ⊗ₘ fc), d', associator_naturality_assoc, d, reassoc_of% h]

/-- Associativity with a unit in the last place is the triangle. -/
theorem assoc_last_unit {a b e ab : B} (k : 𝟙_ B ⟶ e) [IsIso k] {h₁ : a ⊗ b ⟶ ab}
    {g : b ⊗ e ⟶ b} {g' : ab ⊗ e ⟶ ab} (hg : (ρ_ b).hom = b ◁ k ≫ g)
    (hg' : (ρ_ ab).hom = ab ◁ k ≫ g') :
    (α_ a b e).hom ≫ a ◁ g ≫ h₁ = h₁ ▷ e ≫ g' := by
  rw [← cancel_epi ((a ⊗ b) ◁ k), associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← hg, whisker_exchange_assoc, ← hg', rightUnitor_naturality, rightUnitor_tensor_hom,
    Category.assoc]

/-- Associativity with a unit in the first place is the triangle. -/
theorem assoc_first_unit {b c e bc : B} (k : 𝟙_ B ⟶ e) [IsIso k] {h₂ : b ⊗ c ⟶ bc}
    {g : e ⊗ b ⟶ b} {g' : e ⊗ bc ⟶ bc} (hg : (λ_ b).hom = k ▷ b ≫ g)
    (hg' : (λ_ bc).hom = k ▷ bc ≫ g') :
    (α_ e b c).hom ≫ e ◁ h₂ ≫ g' = g ▷ c ≫ h₂ := by
  rw [← cancel_epi (k ▷ b ▷ c), ← comp_whiskerRight_assoc, ← hg,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← hg', leftUnitor_naturality,
    leftUnitor_tensor_hom, Category.assoc, Iso.hom_inv_id_assoc]

/-- A comparison with a unit in the first place is the left unitor when it associates with a
comparison that is the right unitor. -/
theorem leftUnitor_of_assoc {e c : B} (k : 𝟙_ B ≅ e) {m : e ⊗ e ⟶ e} {l : e ⊗ c ⟶ c} [Mono l]
    (hm : (ρ_ e).hom = e ◁ k.hom ≫ m) (h : (α_ e e c).hom ≫ e ◁ l ≫ l = m ▷ c ≫ l) :
    (λ_ c).hom = k.hom ▷ c ≫ l := by
  rw [← Category.assoc, cancel_mono] at h
  have h' : e ◁ (λ_ c).hom = e ◁ (k.hom ▷ c ≫ l) := by
    rw [whiskerLeft_comp, whisker_assoc_symm, Category.assoc, Category.assoc, h,
      ← comp_whiskerRight, ← hm, ← triangle_assoc_comp_right]
  have hc : ∀ {W Z : B} (f g : W ⟶ Z), e ◁ f = e ◁ g → f = g := fun {W Z} f g hfg => by
    refine (whiskerLeft_iff f g).1 ((cancel_mono (k.hom ▷ Z)).1 ?_)
    rw [whisker_exchange, whisker_exchange, hfg]
  exact hc _ _ h'

variable [BraidedCategory B]

/-- Comparisons that respect composition through the interchange of the middle factors associate
at a composite when they do at both factors. -/
theorem assoc_composite {a b c ab bc t a' b' c' ab' bc' t' a'' b'' c'' ab'' bc'' t'' : B}
    {ma : a ⊗ a' ≅ a''} {mb : b ⊗ b' ≅ b''} {mc : c ⊗ c' ≅ c''} {mab : ab ⊗ ab' ⟶ ab''}
        {mbc : bc ⊗ bc' ⟶ bc''} {mt : t ⊗ t' ⟶ t''}
    {h₂ : b ⊗ c ⟶ bc} {k₂ : a ⊗ bc ⟶ t} {h₁ : a ⊗ b ⟶ ab} {k₁ : ab ⊗ c ⟶ t}
    {h₂' : b' ⊗ c' ⟶ bc'} {k₂' : a' ⊗ bc' ⟶ t'} {h₁' : a' ⊗ b' ⟶ ab'} {k₁' : ab' ⊗ c' ⟶ t'}
    {h₂'' : b'' ⊗ c'' ⟶ bc''} {k₂'' : a'' ⊗ bc'' ⟶ t''} {h₁'' : a'' ⊗ b'' ⟶ ab''}
    {k₁'' : ab'' ⊗ c'' ⟶ t''}
    (i₂ : (h₂ ⊗ₘ h₂') ≫ mbc = tensorμ b c b' c' ≫ (mb.hom ⊗ₘ mc.hom) ≫ h₂'')
    (j₂ : (k₂ ⊗ₘ k₂') ≫ mt = tensorμ a bc a' bc' ≫ (ma.hom ⊗ₘ mbc) ≫ k₂'')
    (i₁ : (h₁ ⊗ₘ h₁') ≫ mab = tensorμ a b a' b' ≫ (ma.hom ⊗ₘ mb.hom) ≫ h₁'')
    (j₁ : (k₁ ⊗ₘ k₁') ≫ mt = tensorμ ab c ab' c' ≫ (mab ⊗ₘ mc.hom) ≫ k₁'')
    (e : (α_ a b c).hom ≫ a ◁ h₂ ≫ k₂ = h₁ ▷ c ≫ k₁)
    (e' : (α_ a' b' c').hom ≫ a' ◁ h₂' ≫ k₂' = h₁' ▷ c' ≫ k₁') :
    (α_ a'' b'' c'').hom ≫ a'' ◁ h₂'' ≫ k₂'' = h₁'' ▷ c'' ≫ k₁'' := by
  have hR : ((h₁ ▷ c ≫ k₁) ⊗ₘ (h₁' ▷ c' ≫ k₁')) ≫ mt =
      tensorμ (a ⊗ b) c (a' ⊗ b') c' ≫ ((tensorμ a b a' b' ≫ (ma.hom ⊗ₘ mb.hom)) ⊗ₘ mc.hom) ≫
        h₁'' ▷ c'' ≫ k₁'' := by
    rw [← tensorHom_comp_tensorHom, Category.assoc, j₁, ← tensorHom_id h₁, ← tensorHom_id h₁',
      tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc, i₁, id_tensorHom_id,
      Category.id_comp, ← tensorHom_id h₁'', tensorHom_comp_tensorHom_assoc, Category.comp_id]
    simp only [Category.assoc]
  have hL : (((α_ a b c).hom ≫ a ◁ h₂ ≫ k₂) ⊗ₘ ((α_ a' b' c').hom ≫ a' ◁ h₂' ≫ k₂')) ≫ mt =
      tensorμ (a ⊗ b) c (a' ⊗ b') c' ≫ ((tensorμ a b a' b' ≫ (ma.hom ⊗ₘ mb.hom)) ⊗ₘ mc.hom) ≫
        (α_ a'' b'' c'').hom ≫ a'' ◁ h₂'' ≫ k₂'' := by
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      j₂, ← id_tensorHom a h₂, ← id_tensorHom a' h₂', tensorμ_natural_assoc,
      tensorHom_comp_tensorHom_assoc, i₂, id_tensorHom_id, Category.id_comp,
      ← Category.id_comp ma.hom, ← tensorHom_comp_tensorHom_assoc, id_tensorHom, Category.id_comp,
      ← associator_monoidal_assoc]
    congr 1
    rw [← tensorHom_id (tensorμ a b a' b'), ← id_tensorHom a'',
      show (ma.hom ⊗ₘ (mb.hom ⊗ₘ mc.hom) ≫ h₂'') = (ma.hom ⊗ₘ (mb.hom ⊗ₘ mc.hom)) ≫
          (𝟙 a'' ⊗ₘ h₂'') by
        rw [tensorHom_comp_tensorHom, Category.comp_id],
      Category.assoc, ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  have : IsIso (tensorμ (a ⊗ b) c (a' ⊗ b') c') :=
    ⟨tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  have : IsIso (tensorμ a b a' b') :=
    ⟨tensorδ _ _ _ _, tensorμ_tensorδ _ _ _ _, tensorδ_tensorμ _ _ _ _⟩
  refine (cancel_epi (tensorμ (a ⊗ b) c (a' ⊗ b') c' ≫
    ((tensorμ a b a' b' ≫ (ma.hom ⊗ₘ mb.hom)) ⊗ₘ mc.hom))).1 ?_
  rw [Category.assoc, Category.assoc, ← hL, ← hR, e, e']

end Algebra

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}
  (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))

/-- The two ways to compose the three cells in the row `g` of a grid three long along the object
agree up to the associator. -/
def AssociatesAlong {b : SimplexCategory} (g : ⦋1⦌ ⟶ b) (T : hoCat (gridSpace X x ⦋3⦌ b)) :
    Prop :=
  (α_ ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        g).obj T)
      ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        g).obj T)
      ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        g).obj T)).hom ≫
    ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        g).obj T ◁
      (horizontalIsoAt X x G η (SimplexCategory.δ (0 : Fin 4)) g
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        rfl rfl rfl T).hom) ≫
      (horizontalIsoAt X x G η (SimplexCategory.δ (2 : Fin 4)) g
        (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom =
  ((horizontalIsoAt X x G η (SimplexCategory.δ (3 : Fin 4)) g
        (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        rfl (by ext i; fin_cases i <;> rfl) rfl T).hom ▷
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        g).obj T) ≫
    (horizontalIsoAt X x G η (SimplexCategory.δ (1 : Fin 4)) g
        (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
        (q := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
        (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
        (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
        (by ext i; fin_cases i <;> rfl) T).hom

variable {η}

/-- Associativity passes along isomorphisms of grids. -/
theorem AssociatesAlong.of_iso {b : SimplexCategory} {g : ⦋1⦌ ⟶ b}
    {T T' : hoCat (gridSpace X x ⦋3⦌ b)} (h : AssociatesAlong η g T) (e : T ≅ T') :
    AssociatesAlong η g T' :=
  assoc_of_natural _ _ _ _ _ _ (horizontalIsoAt_naturality η _ g _ _ _ e.hom)
    (horizontalIsoAt_naturality η _ g _ _ _ e.hom) (horizontalIsoAt_naturality η _ g _ _ _ e.hom)
    (horizontalIsoAt_naturality η _ g _ _ _ e.hom) h

/-- Associativity at a row is associativity at that row as a grid one long. -/
theorem associatesAlong_map_row {b b' : SimplexCategory} (χ : b' ⟶ b) (g : ⦋1⦌ ⟶ b')
    {g' : ⦋1⦌ ⟶ b} (hg : g ≫ χ = g') (T : hoCat (gridSpace X x ⦋3⦌ b)) :
    AssociatesAlong η g ((hoCat.map (gridMap X x (𝟙 ⦋3⦌) χ)).obj T) ↔
      AssociatesAlong η g' T :=
  assoc_transport
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (cellFunctor_obj_map_gridMap G _ χ (Category.comp_id _) hg T)
    (horizontalIsoAt_map_gridMap η _ χ _ g (Category.comp_id _) hg _ _ _ _ _ _ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ χ _ g (Category.comp_id _) hg _ _ _ _ _ _ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ χ _ g (Category.comp_id _) hg _ _ _ _ _ _ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ χ _ g (Category.comp_id _) hg _ _ _ _ _ _ T _ _ _)

section Composite

variable [BraidedCategory B]

omit [BraidedCategory B] in
/-- The comparison along the object at a triangle is that at the image of the grid. -/
theorem horizontalIsoAt_eq_image {a a' b b' : SimplexCategory} (ψ : a' ⟶ a) (χ : b' ⟶ b)
    (φ : ⦋2⦌ ⟶ a') (g : ⦋1⦌ ⟶ b') {p q r : ⦋1⦌ ⟶ a'} {p' q' r' : ⦋1⦌ ⟶ a}
    {φ' : ⦋2⦌ ⟶ a} {g' : ⦋1⦌ ⟶ b} (hφ : φ ≫ ψ = φ') (hg : g ≫ χ = g')
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (hp' : SimplexCategory.δ (2 : Fin 3) ≫ φ' = p') (hq' : SimplexCategory.δ (0 : Fin 3) ≫ φ' = q')
    (hr' : SimplexCategory.δ (1 : Fin 3) ≫ φ' = r') (T : hoCat (gridSpace X x a b))
    (pa : (cellFunctor X x G p' g').obj T =
      (cellFunctor X x G p g).obj ((hoCat.map (gridMap X x ψ χ)).obj T))
    (pb : (cellFunctor X x G q' g').obj T =
      (cellFunctor X x G q g).obj ((hoCat.map (gridMap X x ψ χ)).obj T))
    (pr : (cellFunctor X x G r' g').obj T =
      (cellFunctor X x G r g).obj ((hoCat.map (gridMap X x ψ χ)).obj T)) :
    (horizontalIsoAt X x G η φ' g' hp' hq' hr' T).hom =
      (eqToHom pa ⊗ₘ eqToHom pb) ≫
        (horizontalIsoAt X x G η φ g hp hq hr ((hoCat.map (gridMap X x ψ χ)).obj T)).hom ≫
          eqToHom pr.symm := by
  rw [horizontalIsoAt_map_gridMap η ψ χ φ g hφ hg hp hq hr hp' hq' hr' T pa.symm pb.symm pr]
  simp [tensorHom_comp_tensorHom_assoc]

omit [BraidedCategory B] in
/-- The comparison of a composite at equal chains. -/
theorem compositeIsoAt_congr {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    {F : hoCat (Y.homSpace y y) ⥤ B}
    (τ : (edgeFunctor Y y F (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y F (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y F (SimplexCategory.δ (1 : Fin 3)))
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) {S S' : hoCat (endChainSpace Y y a)}
    (h : S = S') (pa : (edgeFunctor Y y F p).obj S = (edgeFunctor Y y F p).obj S')
    (pb : (edgeFunctor Y y F q).obj S = (edgeFunctor Y y F q).obj S')
    (pr : (edgeFunctor Y y F r).obj S = (edgeFunctor Y y F r).obj S') :
    (compositeIsoAt Y y F τ φ hp hq hr S).hom =
      (eqToHom pa ⊗ₘ eqToHom pb) ≫ (compositeIsoAt Y y F τ φ hp hq hr S').hom ≫
        eqToHom pr.symm := by
  subst h
  simp

variable (τ : (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (0 : Fin 3))).prod'
      (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
    edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (1 : Fin 3)))

set_option maxHeartbeats 800000 in
-- the cells of the images are matched through the functors of columns and edges
/-- With the interchange law associativity passes to composites along the identity. -/
theorem associatesAlong_composite
    (hI : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      ((horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
        (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom =
      tensorμ ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T) ≫
        ((compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).hom ⊗ₘ
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).hom) ≫
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom)
    (W : hoCat (gridSpace X x ⦋3⦌ ⦋2⦌))
    (h₀ : AssociatesAlong η (SimplexCategory.δ (0 : Fin 3)) W)
    (h₂ : AssociatesAlong η (SimplexCategory.δ (2 : Fin 3)) W) :
    AssociatesAlong η (SimplexCategory.δ (1 : Fin 3)) W := by
  have key : ∀ (φ : ⦋2⦌ ⟶ ⦋3⦌) {p q r : ⦋1⦌ ⟶ ⦋3⦌} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p)
      (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r),
      ((horizontalIsoAt X x G η φ (SimplexCategory.δ (0 : Fin 3)) hp hq hr W).hom ⊗ₘ
          (horizontalIsoAt X x G η φ (SimplexCategory.δ (2 : Fin 3)) hp hq hr W).hom) ≫
        (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌) (Category.comp_id _)
          (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x r)).obj W)).hom =
      tensorμ ((cellFunctor X x G p (SimplexCategory.δ (0 : Fin 3))).obj W)
          ((cellFunctor X x G q (SimplexCategory.δ (0 : Fin 3))).obj W)
          ((cellFunctor X x G p (SimplexCategory.δ (2 : Fin 3))).obj W)
          ((cellFunctor X x G q (SimplexCategory.δ (2 : Fin 3))).obj W) ≫
        ((compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌) (Category.comp_id _)
            (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x p)).obj W)).hom ⊗ₘ
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌) (Category.comp_id _)
            (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x q)).obj W)).hom) ≫
          (horizontalIsoAt X x G η φ (SimplexCategory.δ (1 : Fin 3)) hp hq hr W).hom := by
    intro φ p q r hp hq hr
    have hc : ∀ {f : ⦋1⦌ ⟶ ⦋2⦌} {c : ⦋1⦌ ⟶ ⦋3⦌}, f ≫ φ = c →
        (hoCat.map (gridColumn X x c)).obj W =
          (hoCat.map (gridColumn X x f)).obj ((hoCat.map (gridMap X x φ (𝟙 ⦋2⦌))).obj W) :=
      fun {f c} h => by
        rw [map_gridColumn_obj_map_gridMap φ (𝟙 ⦋2⦌) h W,
          show endChainsMap (X.idHom x) (𝟙 ⦋2⦌) = 𝟙 _ from (endChains _ _).map_id (op ⦋2⦌),
          hoCat.map_id, Functor.id_obj]
    have hh := fun g : ⦋1⦌ ⟶ ⦋2⦌ => horizontalIsoAt_eq_image (η := η) φ (𝟙 ⦋2⦌) (𝟙 ⦋2⦌) g
      (Category.id_comp φ) (Category.comp_id g) (Category.comp_id _) (Category.comp_id _)
      (Category.comp_id _) hp hq hr W
      (cellFunctor_obj_map_gridMap G φ _ hp (Category.comp_id g) W).symm
      (cellFunctor_obj_map_gridMap G φ _ hq (Category.comp_id g) W).symm
      (cellFunctor_obj_map_gridMap G φ _ hr (Category.comp_id g) W).symm
    have hv := fun {f : ⦋1⦌ ⟶ ⦋2⦌} {c : ⦋1⦌ ⟶ ⦋3⦌} (h : f ≫ φ = c) =>
      compositeIsoAt_congr τ (𝟙 ⦋2⦌) (p := SimplexCategory.δ (0 : Fin 3))
        (q := SimplexCategory.δ (2 : Fin 3)) (r := SimplexCategory.δ (1 : Fin 3))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (hc h)
        (cellFunctor_obj_map_gridMap G φ (𝟙 ⦋2⦌) (g := SimplexCategory.δ (0 : Fin 3))
          (d := SimplexCategory.δ (0 : Fin 3)) h (Category.comp_id _) W).symm
        (cellFunctor_obj_map_gridMap G φ (𝟙 ⦋2⦌) (g := SimplexCategory.δ (2 : Fin 3))
          (d := SimplexCategory.δ (2 : Fin 3)) h (Category.comp_id _) W).symm
        (cellFunctor_obj_map_gridMap G φ (𝟙 ⦋2⦌) (g := SimplexCategory.δ (1 : Fin 3))
          (d := SimplexCategory.δ (1 : Fin 3)) h (Category.comp_id _) W).symm
    rw [hh, hh, hh, hv hr, hv hp, hv hq]
    have ce := fun {f : ⦋1⦌ ⟶ ⦋2⦌} {c : ⦋1⦌ ⟶ ⦋3⦌} (h : f ≫ φ = c) (g : ⦋1⦌ ⟶ ⦋2⦌) =>
      (cellFunctor_obj_map_gridMap G φ (𝟙 ⦋2⦌) h (Category.comp_id g) W).symm
    exact interchange_conj (ce hp (SimplexCategory.δ (0 : Fin 3)))
      (ce hq (SimplexCategory.δ (0 : Fin 3))) (ce hp (SimplexCategory.δ (2 : Fin 3)))
      (ce hq (SimplexCategory.δ (2 : Fin 3))) (ce hr (SimplexCategory.δ (0 : Fin 3)))
      (ce hr (SimplexCategory.δ (2 : Fin 3))) (ce hp (SimplexCategory.δ (1 : Fin 3)))
      (ce hq (SimplexCategory.δ (1 : Fin 3))) (ce hr (SimplexCategory.δ (1 : Fin 3)))
      (hI ((hoCat.map (gridMap X x φ (𝟙 ⦋2⦌))).obj W))
  exact assoc_composite
    (key (SimplexCategory.δ (0 : Fin 4))
      (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl)
    (key (SimplexCategory.δ (2 : Fin 4))
      (p := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
      (q := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
      (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl)
    (key (SimplexCategory.δ (3 : Fin 4))
      (q := SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
      (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
      rfl (by ext i; fin_cases i <;> rfl) rfl)
    (key (SimplexCategory.δ (1 : Fin 4))
      (p := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4))
      (q := SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4))
      (r := SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.δ (2 : Fin 4))
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i <;> rfl))
    h₀ h₂

end Composite

section Degenerate

variable (u : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
  cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌))

/-- The comparison of the unit with a degenerate cell of a grid. -/
def cellUnitIso {a b : SimplexCategory} (z : ⦋0⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) {e : ⦋1⦌ ⟶ a}
    (he : SimplexCategory.σ (0 : Fin 1) ≫ z = e) (T : hoCat (gridSpace X x a b)) :
    𝟙_ B ≅ (cellFunctor X x G e g).obj T :=
  u.app ((hoCat.map (gridMap X x z g)).obj T) ≪≫
    eqToIso (cellFunctor_obj_map_gridMap G z g he (Category.id_comp g) T)

/-- The unit comparison at equal grids. -/
theorem cellUnit_congr {S S' : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)} (h : S = S') :
    u.hom.app S ≫
        eqToHom (congrArg (cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌)).obj h) =
      u.hom.app S' := by
  subst h
  simp

/-- A right unit law moved along equalities. -/
theorem rightUnit_move {a a' q p w : B} (pa : a = a') (pb : q = p) {f : 𝟙_ B ⟶ w} (hw : w = q)
    {f' : 𝟙_ B ⟶ p} (hf : f ≫ eqToHom (hw.trans pb) = f') {K : a' ⊗ p ⟶ a'}
    (h : (ρ_ a).hom = a ◁ (f ≫ eqToHom hw) ≫
      (eqToHom pa ⊗ₘ eqToHom pb) ≫ K ≫ eqToHom pa.symm) :
    (ρ_ a').hom = a' ◁ f' ≫ K := by
  subst pa pb hw hf
  simpa using h

/-- A left unit law moved along equalities. -/
theorem leftUnit_move {a a' q p w : B} (pa : a = a') (pb : q = p) {f : 𝟙_ B ⟶ w} (hw : w = q)
    {f' : 𝟙_ B ⟶ p} (hf : f ≫ eqToHom (hw.trans pb) = f') {K : p ⊗ a' ⟶ a'}
    (h : (λ_ a).hom = (f ≫ eqToHom hw) ▷ a ≫
      (eqToHom pb ⊗ₘ eqToHom pa) ≫ K ≫ eqToHom pa.symm) :
    (λ_ a').hom = f' ▷ a' ≫ K := by
  subst pa pb hw hf
  simpa using h

/-- The right unit law at a cell of any grid. -/
theorem rightUnitor_cell
    (hr : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (ρ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T ◁
            (u.hom.app
                ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
              (cellCompIso X x G (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
                (Category.id_comp _) T).inv)) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) (z : ⦋0⦌ ⟶ a)
    (hz : SimplexCategory.δ (0 : Fin 2) ≫ f = z) {e : ⦋1⦌ ⟶ a}
    (he : SimplexCategory.σ (0 : Fin 1) ≫ z = e) (φ : ⦋2⦌ ⟶ a)
    (hφ : SimplexCategory.σ (1 : Fin 2) ≫ f = φ) (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = f)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = e) (hs : SimplexCategory.δ (1 : Fin 3) ≫ φ = f)
    (T : hoCat (gridSpace X x a b)) :
    (ρ_ ((cellFunctor X x G f g).obj T)).hom =
      (cellFunctor X x G f g).obj T ◁ (cellUnitIso u z g he T).hom ≫
        (horizontalIsoAt X x G η φ g hp hq hs T).hom := by
  have ee : (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) ≫ f = e := by
    rw [Category.assoc, hz, he]
  have pa := cellFunctor_obj_map_gridMap G f g (f := 𝟙 ⦋1⦌) (Category.id_comp f)
    (Category.id_comp g) T
  have pb := cellFunctor_obj_map_gridMap G f g ee (Category.id_comp g) T
  refine rightUnit_move pa pb (f := u.hom.app ((hoCat.map (gridMap X x
      (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj ((hoCat.map (gridMap X x f g)).obj T)))
    (cellFunctor_obj_map_gridMap G _ _ rfl (Category.id_comp _) _) ?_
    ((hr ((hoCat.map (gridMap X x f g)).obj T)).trans ?_)
  · rw [cellUnitIso, Iso.trans_hom, eqToIso.hom, Iso.app_hom,
      ← cellUnit_congr u (map_gridMap_obj_map_gridMap f (SimplexCategory.δ (0 : Fin 2)) g (𝟙 ⦋1⦌)
        hz (Category.id_comp g) T), Category.assoc, eqToHom_trans]
  · rw [horizontalIsoAt_map_gridMap η f g (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌) hφ
      (Category.id_comp g) _ _ _ hp hq hs T pa pb pa.symm]
    simp [cellCompIso]

/-- The left unit law at a cell of any grid. -/
theorem leftUnitor_cell
    (hl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((u.hom.app
              ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) (z : ⦋0⦌ ⟶ a)
    (hz : SimplexCategory.δ (1 : Fin 2) ≫ f = z) {e : ⦋1⦌ ⟶ a}
    (he : SimplexCategory.σ (0 : Fin 1) ≫ z = e) (φ : ⦋2⦌ ⟶ a)
    (hφ : SimplexCategory.σ (0 : Fin 2) ≫ f = φ) (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = e)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = f) (hs : SimplexCategory.δ (1 : Fin 3) ≫ φ = f)
    (T : hoCat (gridSpace X x a b)) :
    (λ_ ((cellFunctor X x G f g).obj T)).hom =
      (cellUnitIso u z g he T).hom ▷ (cellFunctor X x G f g).obj T ≫
        (horizontalIsoAt X x G η φ g hp hq hs T).hom := by
  have ee : (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) ≫ f = e := by
    rw [Category.assoc, hz, he]
  have pa := cellFunctor_obj_map_gridMap G f g (f := 𝟙 ⦋1⦌) (Category.id_comp f)
    (Category.id_comp g) T
  have pb := cellFunctor_obj_map_gridMap G f g ee (Category.id_comp g) T
  refine leftUnit_move pa pb (f := u.hom.app ((hoCat.map (gridMap X x
      (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj ((hoCat.map (gridMap X x f g)).obj T)))
    (cellFunctor_obj_map_gridMap G _ _ rfl (Category.id_comp _) _) ?_
    ((hl ((hoCat.map (gridMap X x f g)).obj T)).trans ?_)
  · rw [cellUnitIso, Iso.trans_hom, eqToIso.hom, Iso.app_hom,
      ← cellUnit_congr u (map_gridMap_obj_map_gridMap f (SimplexCategory.δ (1 : Fin 2)) g (𝟙 ⦋1⦌)
        hz (Category.id_comp g) T), Category.assoc, eqToHom_trans]
  · rw [horizontalIsoAt_map_gridMap η f g (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌) hφ
      (Category.id_comp g) _ _ _ hp hq hs T pb pa pa.symm]
    simp [cellCompIso]

/-- Associativity holds when the last cell along the object is an identity. -/
theorem associatesAlong_of_last_unit
    (hr : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (ρ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T ◁
            (u.hom.app
                ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
              (cellCompIso X x G (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
                (Category.id_comp _) T).inv)) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) :
    AssociatesAlong η (𝟙 ⦋1⦌)
      ((hoCat.map (gridMap X x (SimplexCategory.σ (2 : Fin 3)) (𝟙 ⦋1⦌))).obj U) := by
  have k : ∀ {f : ⦋1⦌ ⟶ ⦋3⦌} {c : ⦋1⦌ ⟶ ⦋2⦌}, f ≫ SimplexCategory.σ (2 : Fin 3) = c →
      (cellFunctor X x G f (𝟙 ⦋1⦌)).obj
          ((hoCat.map (gridMap X x (SimplexCategory.σ (2 : Fin 3)) (𝟙 ⦋1⦌))).obj U) =
        (cellFunctor X x G c (𝟙 ⦋1⦌)).obj U :=
    fun h => cellFunctor_obj_map_gridMap G _ _ h (Category.id_comp _) U
  let z : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 2
  have hb := rightUnitor_cell u hr (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌) z
    (by ext i; fin_cases i; rfl) (e := SimplexCategory.σ (0 : Fin 1) ≫ z) rfl
    (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) rfl
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) U
  have hab := rightUnitor_cell u hr (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) z
    (by ext i; fin_cases i; rfl) (e := SimplexCategory.σ (0 : Fin 1) ≫ z) rfl
    (SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) rfl
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) U
  refine (assoc_transport (k (c := SimplexCategory.δ (2 : Fin 3)) ?_)
    (k (c := SimplexCategory.δ (0 : Fin 3)) ?_) (k (c := SimplexCategory.σ (0 : Fin 1) ≫ z) ?_)
    (k (c := SimplexCategory.δ (1 : Fin 3)) ?_) (k (c := SimplexCategory.δ (0 : Fin 3)) ?_)
    (k (c := SimplexCategory.δ (1 : Fin 3)) ?_)
    (horizontalIsoAt_map_gridMap η _ _ _ _
      (φ' := SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := 𝟙 ⦋2⦌) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := 𝟙 ⦋2⦌) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _
      (φ' := SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)).2 (assoc_last_unit _ hb hab)
  all_goals ext i; fin_cases i <;> rfl

/-- The left unit law along the object follows from the right one and associativity. -/
theorem leftUnitor_of_associatesAlong
    (hr : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (ρ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T ◁
            (u.hom.app
                ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
              (cellCompIso X x G (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
                (Category.id_comp _) T).inv)) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (ha : ∀ T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌), AssociatesAlong η (𝟙 ⦋1⦌) T)
    (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌)) :
    (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      ((u.hom.app
            ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
          (cellCompIso X x G (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
            (Category.id_comp _) T).inv) ▷
            (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
        (horizontalIsoAt X x G η (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  let ψ : ⦋3⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2)
  let e : ⦋1⦌ ⟶ ⦋1⦌ := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)
  have k : ∀ {f : ⦋1⦌ ⟶ ⦋3⦌} {c : ⦋1⦌ ⟶ ⦋1⦌}, f ≫ ψ = c →
      (cellFunctor X x G f (𝟙 ⦋1⦌)).obj ((hoCat.map (gridMap X x ψ (𝟙 ⦋1⦌))).obj T) =
        (cellFunctor X x G c (𝟙 ⦋1⦌)).obj T :=
    fun h => cellFunctor_obj_map_gridMap G _ _ h (Category.id_comp _) T
  have hm := rightUnitor_cell u hr e (𝟙 ⦋1⦌) (SimplexCategory.δ (1 : Fin 2))
    (by ext i; fin_cases i; rfl) (e := e) rfl
    (SimplexCategory.σ (1 : Fin 2) ≫ e) rfl
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) T
  have h := (assoc_transport (k (c := e) ?_) (k (c := e) ?_) (k (c := 𝟙 ⦋1⦌) ?_)
    (k (c := e) ?_) (k (c := 𝟙 ⦋1⦌) ?_) (k (c := 𝟙 ⦋1⦌) ?_)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := SimplexCategory.σ (0 : Fin 2)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := SimplexCategory.σ (0 : Fin 2)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _
      (φ' := SimplexCategory.σ (1 : Fin 2) ≫ e) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ T _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := SimplexCategory.σ (0 : Fin 2)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ T _ _ _)).1 (ha _)
  · refine (leftUnitor_of_assoc _ hm h).trans ?_
    simp [cellUnitIso, cellCompIso]
  all_goals ext i; fin_cases i <;> rfl

/-- Associativity holds when the first cell along the object is an identity. -/
theorem associatesAlong_of_first_unit
    (hl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((u.hom.app
              ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) :
    AssociatesAlong η (𝟙 ⦋1⦌)
      ((hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 3)) (𝟙 ⦋1⦌))).obj U) := by
  have k : ∀ {f : ⦋1⦌ ⟶ ⦋3⦌} {c : ⦋1⦌ ⟶ ⦋2⦌}, f ≫ SimplexCategory.σ (0 : Fin 3) = c →
      (cellFunctor X x G f (𝟙 ⦋1⦌)).obj
          ((hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 3)) (𝟙 ⦋1⦌))).obj U) =
        (cellFunctor X x G c (𝟙 ⦋1⦌)).obj U :=
    fun h => cellFunctor_obj_map_gridMap G _ _ h (Category.id_comp _) U
  let z : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ 0
  have hb := leftUnitor_cell u hl (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌) z
    (by ext i; fin_cases i; rfl) (e := SimplexCategory.σ (0 : Fin 1) ≫ z) rfl
    (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) rfl
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) U
  have hbc := leftUnitor_cell u hl (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) z
    (by ext i; fin_cases i; rfl) (e := SimplexCategory.σ (0 : Fin 1) ≫ z) rfl
    (SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) rfl
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) U
  refine (assoc_transport (k (c := SimplexCategory.σ (0 : Fin 1) ≫ z) ?_)
    (k (c := SimplexCategory.δ (2 : Fin 3)) ?_) (k (c := SimplexCategory.δ (0 : Fin 3)) ?_)
    (k (c := SimplexCategory.δ (2 : Fin 3)) ?_) (k (c := SimplexCategory.δ (1 : Fin 3)) ?_)
    (k (c := SimplexCategory.δ (1 : Fin 3)) ?_)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := 𝟙 ⦋2⦌) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _
      (φ' := SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _
      (φ' := SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3)) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)
    (horizontalIsoAt_map_gridMap η _ _ _ _ (φ' := 𝟙 ⦋2⦌) ?_
      (Category.id_comp _) _ _ _ ?_ ?_ ?_ U _ _ _)).2 (assoc_first_unit _ hb hbc)
  all_goals ext i; fin_cases i <;> rfl

end Degenerate

end HigherFusion

end
