import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows
import Canon.Lemmas.InfinityCat.PrismTetrahedron

/-!
# Composition of families of vertical arrows

For an inner fibration `q` and maps `a`, `b`, `c` over one map to the base, families of vertical
arrows from `a` to `b` and from `b` to `c` at the same points have composites, exhibited by
prisms over constant ones.  Composites are unique up to homotopy over the points, homotopies of
the factors give homotopies of composites, and composition is associative up to such homotopy.
In particular a family of arrows from `o` to `d` acts by precomposition, and one from `b` to `c`
by postcomposition.

## Main definitions and results

* `InfinityCat.sectionArrows.IsComposite`: composites, with `comp` and `exists_isComposite`.
* `InfinityCat.sectionArrows.exists_precomposition`, `exists_postcomposition`.
* `InfinityCat.sectionArrows.IsComposite.assoc`, `IsComposite.assoc'`,
  `IsComposite.exists_homotopy_assoc`: associativity.
* `InfinityCat.sectionArrows.IsComposite.exists_homotopy`: invariance under homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

variable {E S Z L L' : SSet.{u}}

/-- Prisms over the second horn extend relative to a simplicial subset of their base. -/
theorem exists_vertical_comp_rel (q : E ⟶ S) [InnerFibration q] {B : SSet.{u}} (i : B ⟶ L) [Mono i]
    (F G : L ⊗ Δ[1] ⟶ E) (s : L ⟶ S) (hF : F ≫ q = fst _ _ ≫ s) (hG : G ≫ q = fst _ _ ≫ s)
    (h : ι₁ ≫ F = ι₀ ≫ G) (P₀ : B ⊗ Δ[2] ⟶ E) (hP₀ : P₀ ≫ q = fst _ _ ≫ i ≫ s)
    (hP₀₂ : (B ◁ stdSimplex.δ 2) ≫ P₀ = i ▷ Δ[1] ≫ F)
    (hP₀₀ : (B ◁ stdSimplex.δ 0) ≫ P₀ = i ▷ Δ[1] ≫ G) :
    ∃ P : L ⊗ Δ[2] ⟶ E, P ≫ q = fst _ _ ≫ s ∧ (L ◁ stdSimplex.δ 2) ≫ P = F ∧
      (L ◁ stdSimplex.δ 0) ≫ P = G ∧ i ▷ Δ[2] ≫ P = P₀ := by
  let k := (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι
  have hL := horn₂₁.isPushout.{u}.map (tensorLeft L)
  have hB := horn₂₁.isPushout.{u}.map (tensorLeft B)
  have w : (tensorLeft L).map (stdSimplex.δ (0 : Fin 2)) ≫ F =
      (tensorLeft L).map (stdSimplex.δ (1 : Fin 2)) ≫ G := by
    change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
    rw [SSet.KanHomotopy.whiskerLeft_δ_zero, SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc,
      Category.assoc, h]
  let c₁ : L ⊗ (Λ[2, 1] : SSet.{u}) ⟶ E := hL.desc F G w
  have hc₀₁ : (L ◁ horn₂₁.ι₀₁) ≫ c₁ = F := hL.inl_desc _ _ w
  have hc₁₂ : (L ◁ horn₂₁.ι₁₂) ≫ c₁ = G := hL.inr_desc _ _ w
  have hi : i ▷ (Λ[2, 1] : SSet.{u}) ≫ c₁ = B ◁ k ≫ P₀ := by
    refine hB.hom_ext ?_ ?_
    · change (B ◁ horn₂₁.ι₀₁) ≫ _ = (B ◁ horn₂₁.ι₀₁) ≫ _
      rw [whisker_exchange_assoc, hc₀₁, ← MonoidalCategory.whiskerLeft_comp_assoc]
      exact hP₀₂.symm.trans (congrArg (fun g => B ◁ g ≫ P₀) (horn.ι_ι 1 2 (by simp)).symm)
    · change (B ◁ horn₂₁.ι₁₂) ≫ _ = (B ◁ horn₂₁.ι₁₂) ≫ _
      rw [whisker_exchange_assoc, hc₁₂, ← MonoidalCategory.whiskerLeft_comp_assoc]
      exact hP₀₀.symm.trans (congrArg (fun g => B ◁ g ≫ P₀) (horn.ι_ι 1 0 (by simp)).symm)
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i k
  let top : sq.pt ⟶ E := sq.isPushout.desc c₁ P₀ hi
  have hl : HasLiftingProperty sq.ι q := innerAnodyneExtensions_pushoutObjObjι sq
    (innerAnodyneExtensions.horn_ι (i := (1 : Fin 3)) (by decide) (by decide)) _
    (mem_innerFibrations q)
  have sqc : CommSq top sq.ι q (fst L _ ≫ s) := ⟨by
    apply sq.hom_ext
    · rw [← Category.assoc, sq.isPushout.inl_desc, sq.inl_ι_assoc]
      refine hL.hom_ext ?_ ?_
      · change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
        rw [reassoc_of% hc₀₁, hF]
        exact rfl
      · change (L ◁ _) ≫ _ = (L ◁ _) ≫ _
        rw [reassoc_of% hc₁₂, hG]
        exact rfl
    · rw [← Category.assoc, sq.isPushout.inr_desc, sq.inr_ι_assoc, hP₀]
      exact (whiskerRight_fst_assoc _ _ _).symm⟩
  have hK : (L ◁ k) ≫ sqc.lift = c₁ := by
    have e : sq.inl ≫ sq.ι = L ◁ k := sq.inl_ι
    rw [← e, Category.assoc, sqc.fac_left]
    exact sq.isPushout.inl_desc _ _ _
  refine ⟨sqc.lift, sqc.fac_right, ?_, ?_, ?_⟩
  · rw [← horn.ι_ι 1 2 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK, ← horn₂₁.ι₀₁, hc₀₁]
  · rw [← horn.ι_ι 1 0 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hK, ← horn₂₁.ι₁₂, hc₁₂]
  · have e : sq.inr ≫ sq.ι = i ▷ Δ[2] := sq.inr_ι
    rw [← e, Category.assoc, sqc.fac_left]
    exact sq.isPushout.inr_desc _ _ _

/-- The first and last vertex of the long edge of a prism are the first of the short edge `2` and
the last of the short edge `0`. -/
theorem ι_whiskerLeft_δ_one (L : SSet.{u}) :
    ι₀ ≫ L ◁ stdSimplex.δ (1 : Fin 3) = ι₀ ≫ L ◁ stdSimplex.δ 2 ∧
      ι₁ ≫ L ◁ stdSimplex.δ (1 : Fin 3) = ι₁ ≫ L ◁ stdSimplex.δ 0 := by
  constructor
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp [SSet.ι₀, const_comp]
      congr 1)
  · exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by
      simp [SSet.ι₁, const_comp]
      congr 1)

namespace sectionArrows

variable {q : E ⟶ S} {a b c d : Z ⟶ E}

/-- The cylinder of a family of arrows, with the family first. -/
abbrev cylinder (m : L ⟶ sectionArrows q a b) : L ⊗ Δ[1] ⟶ E :=
  (β_ L Δ[1]).hom ≫ arrow m

/-- The cylinder starts at the value of `a`. -/
theorem ι₀_cylinder (m : L ⟶ sectionArrows q a b) : ι₀ ≫ cylinder m = m ≫ proj q a b ≫ a := by
  rw [SSet.ι₀, ← Category.assoc, lift_braiding_hom, endIncl_zero_arrow]

/-- The cylinder ends at the value of `b`. -/
theorem ι₁_cylinder (m : L ⟶ sectionArrows q a b) : ι₁ ≫ cylinder m = m ≫ proj q a b ≫ b := by
  rw [SSet.ι₁, ← Category.assoc, lift_braiding_hom, endIncl_one_arrow]

/-- The cylinder is vertical. -/
theorem cylinder_comp_proj (m : L ⟶ sectionArrows q a b) :
    cylinder m ≫ q = fst _ _ ≫ m ≫ proj q a b ≫ a ≫ q := by
  rw [Category.assoc, arrow_comp_proj, braiding_hom_snd_assoc]

/-- The cylinder of a composite. -/
theorem cylinder_comp (g : L' ⟶ L) (m : L ⟶ sectionArrows q a b) :
    cylinder (g ≫ m) = g ▷ Δ[1] ≫ cylinder m := by
  rw [cylinder, arrow_comp, BraidedCategory.braiding_naturality_left_assoc]

/-- Families with the same points and cylinder are equal. -/
theorem hom_ext_cylinder {m m' : L ⟶ sectionArrows q a b} (h : m ≫ proj q a b = m' ≫ proj q a b)
    (h' : cylinder m = cylinder m') : m = m' :=
  hom_ext h ((cancel_epi (β_ L Δ[1]).hom).1 h')

/-- A family of arrows is given by its points and its cylinder. -/
theorem exists_lift_cylinder (x : L ⟶ Z) (H : L ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ H = x ≫ a)
    (h₁ : ι₁ ≫ H = x ≫ b) (hq : H ≫ q = fst _ _ ≫ x ≫ a ≫ q) :
    ∃ m : L ⟶ sectionArrows q a b, m ≫ proj q a b = x ∧ cylinder m = H := by
  obtain ⟨m, hm, hm'⟩ := exists_lift (q := q) (a := a) (b := b) x ((β_ Δ[1] L).hom ≫ H)
    (by rw [← Category.assoc, lift_braiding_hom, ← h₀]; rfl)
    (by rw [← Category.assoc, lift_braiding_hom, ← h₁]; rfl)
    (by rw [Category.assoc, hq, braiding_hom_fst_assoc])
  exact ⟨m, hm, by rw [cylinder, hm', SymmetricCategory.symmetry_assoc]⟩

/-- The families `m` and `m'` of arrows at the same points have the composite `r`, exhibited by a
prism over a constant one. -/
structure IsComposite (m : L ⟶ sectionArrows q a b) (m' : L ⟶ sectionArrows q b c)
    (r : L ⟶ sectionArrows q a c) : Prop where
  proj_snd : m' ≫ proj q b c = m ≫ proj q a b
  proj_comp : r ≫ proj q a c = m ≫ proj q a b
  exists_prism : ∃ P : L ⊗ Δ[2] ⟶ E, P ≫ q = fst _ _ ≫ m ≫ proj q a b ≫ a ≫ q ∧
    (L ◁ stdSimplex.δ 2) ≫ P = cylinder m ∧ (L ◁ stdSimplex.δ 0) ≫ P = cylinder m' ∧
      (L ◁ stdSimplex.δ 1) ≫ P = cylinder r

/-- Composites restrict. -/
theorem IsComposite.comp {m : L ⟶ sectionArrows q a b} {m' : L ⟶ sectionArrows q b c}
    {r : L ⟶ sectionArrows q a c} (h : IsComposite m m' r) (g : L' ⟶ L) :
    IsComposite (g ≫ m) (g ≫ m') (g ≫ r) := by
  obtain ⟨h₁, h₂, P, hPq, hP₂, hP₀, hP₁⟩ := h
  refine ⟨by rw [Category.assoc, Category.assoc, h₁], by rw [Category.assoc, Category.assoc, h₂],
    g ▷ Δ[2] ≫ P, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hPq, whiskerRight_fst_assoc]
    simp only [Category.assoc]
  · rw [whisker_exchange_assoc, hP₂, cylinder_comp]
  · rw [whisker_exchange_assoc, hP₀, cylinder_comp]
  · rw [whisker_exchange_assoc, hP₁, cylinder_comp]

variable [InnerFibration q]

/-- Families of arrows at the same points have composites. -/
theorem exists_isComposite (hab : a ≫ q = b ≫ q) (m : L ⟶ sectionArrows q a b)
    (m' : L ⟶ sectionArrows q b c) (h : m' ≫ proj q b c = m ≫ proj q a b) :
    ∃ r, IsComposite m m' r := by
  obtain ⟨P, hPq, hP₂, hP₀⟩ := exists_vertical_comp q (cylinder m) (cylinder m')
    (m ≫ proj q a b ≫ a ≫ q) (cylinder_comp_proj m)
    (by rw [cylinder_comp_proj, reassoc_of% h, hab])
    (by rw [ι₁_cylinder, ι₀_cylinder, reassoc_of% h])
  obtain ⟨r, hr, hr'⟩ := exists_lift_cylinder (q := q) (a := a) (b := c) (m ≫ proj q a b)
    ((L ◁ stdSimplex.δ 1) ≫ P)
    (by rw [← Category.assoc, (ι_whiskerLeft_δ_one L).1, Category.assoc, hP₂, ι₀_cylinder,
      Category.assoc])
    (by rw [← Category.assoc, (ι_whiskerLeft_δ_one L).2, Category.assoc, hP₀, ι₁_cylinder,
      reassoc_of% h, Category.assoc])
    (by rw [Category.assoc, hPq, whiskerLeft_fst_assoc, Category.assoc])
  exact ⟨r, h, hr, P, hPq, hP₂, hP₀, hr'.symm⟩

/-- A section of arrows from `a` to `b` acts on arrows out of `b` by precomposition. -/
theorem exists_precomposition (hab : a ≫ q = b ≫ q) (ε : Z ⟶ sectionArrows q a b)
    (hε : ε ≫ proj q a b = 𝟙 Z) :
    ∃ f : sectionArrows q b c ⟶ sectionArrows q a c, f ≫ proj q a c = proj q b c ∧
      IsComposite (proj q b c ≫ ε) (𝟙 _) f := by
  obtain ⟨f, hf⟩ := exists_isComposite hab (proj q b c ≫ ε) (𝟙 (sectionArrows q b c))
    (by rw [Category.id_comp, Category.assoc, hε, Category.comp_id])
  exact ⟨f, by rw [hf.proj_comp, Category.assoc, hε, Category.comp_id], hf⟩

/-- A section of arrows from `b` to `c` acts on arrows into `b` by postcomposition. -/
theorem exists_postcomposition (hab : a ≫ q = b ≫ q) (η : Z ⟶ sectionArrows q b c)
    (hη : η ≫ proj q b c = 𝟙 Z) :
    ∃ f : sectionArrows q a b ⟶ sectionArrows q a c, f ≫ proj q a c = proj q a b ∧
      IsComposite (𝟙 _) (proj q a b ≫ η) f := by
  obtain ⟨f, hf⟩ := exists_isComposite hab (𝟙 (sectionArrows q a b)) (proj q a b ≫ η)
    (by rw [Category.id_comp, Category.assoc, hη, Category.comp_id])
  exact ⟨f, by rw [hf.proj_comp, Category.id_comp], hf⟩

variable {m₁ : L ⟶ sectionArrows q a b} {m₂ : L ⟶ sectionArrows q b c}
  {m₃ : L ⟶ sectionArrows q c d} {r₁₂ : L ⟶ sectionArrows q a c} {r₂₃ : L ⟶ sectionArrows q b d}
  {r : L ⟶ sectionArrows q a d}

/-- **Associativity**: a composite with a composite of the last two is one of the composite of
the first two with the last. -/
theorem IsComposite.assoc (hab : a ≫ q = b ≫ q) (h₁₂ : IsComposite m₁ m₂ r₁₂)
    (h₂₃ : IsComposite m₂ m₃ r₂₃) (h : IsComposite m₁ r₂₃ r) : IsComposite r₁₂ m₃ r := by
  obtain ⟨t₃, e₃, a₂, a₀, a₁⟩ := h₁₂.exists_prism
  obtain ⟨t₀, e₀, b₂, b₀, b₁⟩ := h₂₃.exists_prism
  obtain ⟨t₂, e₂, c₂, c₀, c₁⟩ := h.exists_prism
  obtain ⟨t, d₀, d₁, d₂, dq⟩ := exists_face_one_over (q := q) t₀ t₂ t₃
    (fst L Δ[3] ≫ m₁ ≫ proj q a b ≫ a ≫ q)
    (b₂.trans a₀.symm) (b₁.trans c₀.symm) (c₂.trans a₂.symm)
    (by rw [e₀, whiskerLeft_fst_assoc, reassoc_of% h₁₂.proj_snd, hab])
    (by rw [e₂, whiskerLeft_fst_assoc]) (by rw [e₃, whiskerLeft_fst_assoc])
  refine ⟨?_, h.proj_comp.trans h₁₂.proj_comp.symm, t, ?_, d₂.trans a₁, d₀.trans b₀, d₁.trans c₁⟩
  · rw [h₂₃.proj_snd, h₁₂.proj_snd, h₁₂.proj_comp]
  · rw [dq, whiskerLeft_fst_assoc, reassoc_of% h₁₂.proj_comp]

/-- **Associativity**, in the other direction. -/
theorem IsComposite.assoc' (hab : a ≫ q = b ≫ q) (h₁₂ : IsComposite m₁ m₂ r₁₂)
    (h₂₃ : IsComposite m₂ m₃ r₂₃) (h : IsComposite r₁₂ m₃ r) : IsComposite m₁ r₂₃ r := by
  obtain ⟨t₃, e₃, a₂, a₀, a₁⟩ := h₁₂.exists_prism
  obtain ⟨t₀, e₀, b₂, b₀, b₁⟩ := h₂₃.exists_prism
  obtain ⟨t₁, e₁, c₂, c₀, c₁⟩ := h.exists_prism
  obtain ⟨t, d₀, d₁, d₂, dq⟩ := exists_face_two_over (q := q) t₀ t₁ t₃
    (fst L Δ[3] ≫ m₁ ≫ proj q a b ≫ a ≫ q)
    (c₂.trans a₁.symm) (b₂.trans a₀.symm) (b₀.trans c₀.symm)
    (by rw [e₀, whiskerLeft_fst_assoc, reassoc_of% h₁₂.proj_snd, hab])
    (by rw [e₁, whiskerLeft_fst_assoc, reassoc_of% h₁₂.proj_comp])
    (by rw [e₃, whiskerLeft_fst_assoc])
  refine ⟨h₂₃.proj_comp.trans h₁₂.proj_snd, h.proj_comp.trans h₁₂.proj_comp, t, ?_, d₂.trans a₂,
    d₀.trans b₁, d₁.trans c₁⟩
  rw [dq, whiskerLeft_fst_assoc]

/-- **Homotopies of the factors give homotopies of composites.** -/
theorem IsComposite.exists_homotopy (hab : a ≫ q = b ≫ q)
    {M : Δ[1] ⊗ L ⟶ sectionArrows q a b} {M' : Δ[1] ⊗ L ⟶ sectionArrows q b c}
    (hM : M' ≫ proj q b c = M ≫ proj q a b) {r : Fin 2 → (L ⟶ sectionArrows q a c)}
    (h : ∀ i, IsComposite (endIncl i L ≫ M) (endIncl i L ≫ M') (r i)) :
    ∃ R : Δ[1] ⊗ L ⟶ sectionArrows q a c, IsComposite M M' R ∧ ∀ i, endIncl i L ≫ R = r i := by
  choose P hPq hP₂ hP₀ hP₁ using fun i => (h i).exists_prism
  let e : ((⊥ : L.Subcomplex) : SSet.{u}) ⟶ L := (⊥ : L.Subcomplex).ι
  let c₀ : Δ[1] ⊗ ((⊥ : L.Subcomplex) : SSet.{u}) ⟶ (ihom (Δ[2] : SSet.{u})).obj E :=
    { app := fun d ↦ ↾fun x ↦ (x.2.2 : False).elim
      naturality := fun d d' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2.2 : False).elim }
  obtain ⟨w, hw, -⟩ := endsUnion.exists_desc e
    (fun i => MonoidalClosed.curry ((β_ Δ[2] L).hom ≫ P i)) c₀
    (fun i => SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (x.2 : False).elim)
  let U : SSet.{u} := (endsUnion e : SSet.{u})
  let P₀ : U ⊗ Δ[2] ⟶ E := (β_ U Δ[2]).hom ≫ MonoidalClosed.uncurry w
  have hP₀' : ∀ i, endsUnion.ofEnd e i ▷ Δ[2] ≫ P₀ = P i := fun i => by
    rw [BraidedCategory.braiding_naturality_left_assoc, ← MonoidalClosed.uncurry_natural_left,
      hw, MonoidalClosed.uncurry_curry, SymmetricCategory.symmetry_assoc]
  have hext : ∀ {X Y : SSet.{u}} {f g : U ⊗ X ⟶ Y},
      (∀ i, endsUnion.ofEnd e i ▷ X ≫ f = endsUnion.ofEnd e i ▷ X ≫ g) → f = g := by
    intro X Y f g hfg
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    obtain ⟨z, x⟩ := z
    rcases endsUnion.cases e z with ⟨l, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hfg 0) n) ((l, x) : (L ⊗ X : SSet.{u}).obj n)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app (hfg 1) n) ((l, x) : (L ⊗ X : SSet.{u}).obj n)
    · exact (l.2.2 : False).elim
  have hι : ∀ i (X : SSet.{u}), endsUnion.ofEnd e i ▷ X ≫ (endsUnion e).ι ▷ X = endIncl i L ▷ X :=
    fun i X => by rw [← comp_whiskerRight, endsUnion.ofEnd_ι]
  obtain ⟨T, hTq, hT₂, hT₀, hTU⟩ := exists_vertical_comp_rel q (endsUnion e).ι (cylinder M)
    (cylinder M') (M ≫ proj q a b ≫ a ≫ q) (cylinder_comp_proj M)
    (by rw [cylinder_comp_proj, reassoc_of% hM, hab])
    (by rw [ι₁_cylinder, ι₀_cylinder, reassoc_of% hM]) P₀
    (hext fun i => by
      rw [reassoc_of% hP₀' i, hPq, whiskerRight_fst_assoc, reassoc_of% endsUnion.ofEnd_ι e i]
      simp only [Category.assoc])
    (hext fun i => by
      rw [← whisker_exchange_assoc, hP₀', hP₂, cylinder_comp, reassoc_of% hι i])
    (hext fun i => by
      rw [← whisker_exchange_assoc, hP₀', hP₀, cylinder_comp, reassoc_of% hι i])
  obtain ⟨R, hR, hR'⟩ := exists_lift_cylinder (q := q) (a := a) (b := c) (M ≫ proj q a b)
    (((Δ[1] ⊗ L : SSet.{u}) ◁ stdSimplex.δ 1) ≫ T)
    (by rw [← Category.assoc, (ι_whiskerLeft_δ_one _).1, Category.assoc, hT₂, ι₀_cylinder,
      Category.assoc])
    (by rw [← Category.assoc, (ι_whiskerLeft_δ_one _).2, Category.assoc, hT₀, ι₁_cylinder,
      reassoc_of% hM, Category.assoc])
    (by rw [Category.assoc, hTq, whiskerLeft_fst_assoc, Category.assoc])
  refine ⟨R, ⟨hM, hR, T, hTq, hT₂, hT₀, hR'.symm⟩, fun i => hom_ext_cylinder ?_ ?_⟩
  · rw [Category.assoc, hR, (h i).proj_comp, Category.assoc]
  · rw [cylinder_comp, hR', ← whisker_exchange_assoc, ← reassoc_of% hι i Δ[2], hTU, hP₀', hP₁]

/-- **Composites are unique up to homotopy over the points.** -/
theorem IsComposite.exists_homotopy_of_eq (hab : a ≫ q = b ≫ q) {m : L ⟶ sectionArrows q a b}
    {m' : L ⟶ sectionArrows q b c} {r r' : L ⟶ sectionArrows q a c} (h : IsComposite m m' r)
    (h' : IsComposite m m' r') :
    ∃ H : Δ[1] ⊗ L ⟶ sectionArrows q a c, H ≫ proj q a c = snd _ _ ≫ m ≫ proj q a b ∧
      endIncl 0 L ≫ H = r ∧ endIncl 1 L ≫ H = r' := by
  obtain ⟨R, hR, hRi⟩ := IsComposite.exists_homotopy hab (M := snd _ _ ≫ m) (M' := snd _ _ ≫ m')
    (by rw [Category.assoc, Category.assoc, h.proj_snd]) (r := ![r, r'])
    (fun i => by
      rw [lift_snd_assoc, lift_snd_assoc, Category.id_comp, Category.id_comp]
      match i with
      | 0 => exact h
      | 1 => exact h')
  exact ⟨R, by rw [hR.proj_comp, Category.assoc], hRi 0, hRi 1⟩

/-- **The two ways of composing three families are homotopic over the points.**  In particular
precomposition commutes with postcomposition up to homotopy. -/
theorem IsComposite.exists_homotopy_assoc (hab : a ≫ q = b ≫ q) (hbc : b ≫ q = c ≫ q)
    {m₁ : L ⟶ sectionArrows q a b} {m₂ : L ⟶ sectionArrows q b c} {m₃ : L ⟶ sectionArrows q c d}
    {r₁₂ : L ⟶ sectionArrows q a c} {r₂₃ : L ⟶ sectionArrows q b d}
    {r r' : L ⟶ sectionArrows q a d} (h₁₂ : IsComposite m₁ m₂ r₁₂) (h₂₃ : IsComposite m₂ m₃ r₂₃)
    (h : IsComposite m₁ r₂₃ r) (h' : IsComposite r₁₂ m₃ r') :
    ∃ H : Δ[1] ⊗ L ⟶ sectionArrows q a d, H ≫ proj q a d = snd _ _ ≫ m₁ ≫ proj q a b ∧
      endIncl 0 L ≫ H = r ∧ endIncl 1 L ≫ H = r' := by
  obtain ⟨H, hH, h₀, h₁⟩ := (h₁₂.assoc hab h₂₃ h).exists_homotopy_of_eq (hab.trans hbc) h'
  exact ⟨H, by rw [hH, h₁₂.proj_comp], h₀, h₁⟩

end sectionArrows

end InfinityCat
