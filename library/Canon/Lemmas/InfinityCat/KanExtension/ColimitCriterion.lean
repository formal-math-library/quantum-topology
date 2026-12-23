import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.KanExtension.ColimitTransportNerve
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Colimit cones over a coCartesian fibration over the nerve of a category

Let `p : X ⟶ nerve D` be a coCartesian fibration.  A cone in a fibre is a colimit cone over `p`
when every transport of it is a colimit cone in its fibre.  A diagram over a cone in `D` has a
colimit cone over that cone when the transported diagram has one in the fibre over the apex
(Lurie, *Higher topos theory*, Propositions 4.3.1.10 and 4.3.1.11).

## Main results

* `InfinityCat.NerveCone.isColimitOver_of_fibre`: the criterion in a fibre.
* `InfinityCat.NerveCone.isColimitOver_of_toApex`: colimit cones move back from the apex.
* `InfinityCat.NerveCone.exists_isColimitOver`: existence over a given cone in the base.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.NerveCone

/-- A functor is determined by its map of nerves. -/
theorem nerveMap_injective {J D : Type u} [Category.{v} J] [Category.{v} D] {Φ Φ' : J ⥤ D}
    (h : nerveMap Φ = nerveMap Φ') : Φ = Φ' := by
  refine CategoryTheory.Functor.ext
    (fun z ↦ congrArg (fun w : nerve J ⟶ nerve D ↦
      (w.app (op ⦋0⦌) (nerveEquiv.symm z)).obj 0) h) fun z z' f ↦ ?_
  have e : Arrow.mk (Φ.map f) = Arrow.mk (Φ'.map f) :=
    congrArg (fun w : nerve J ⟶ nerve D ↦ Arrow.mk
      (ComposableArrows.hom (w.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))) h
  obtain ⟨_, _, e'⟩ := (Arrow.mk_eq_mk_iff _ _).1 e
  exact e'

/-! ### Moving the vertices of a cone -/

section Move

variable {K : Type u} [Category.{v} K] {r : ℕ}

/-- There is at most one morphism to a vertex of the right part. -/
theorem hom_right_subsingleton (z : Join K (Fin (r + 1))) (j : Fin (r + 1)) :
    Subsingleton (z ⟶ Join.right j) := by
  rcases z with a | i
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton (ULift (i ⟶ j)))

/-- Functors into `K ⋆ [r]` with the same values, all in the right part, are equal. -/
theorem functor_ext_right {J : Type u} [Category.{v} J] (A B : J ⥤ Join K (Fin (r + 1)))
    (T : J → Fin (r + 1)) (hA : ∀ z, A.obj z = .right (T z)) (hB : ∀ z, B.obj z = .right (T z)) :
    A = B :=
  CategoryTheory.Functor.ext (fun z ↦ (hA z).trans (hB z).symm) fun z z' _ ↦
    (hA z' ▸ hom_right_subsingleton (A.obj z) (T z') : Subsingleton (A.obj z ⟶ A.obj z')).elim _ _

/-- The vertex of `[r]` under an object: `0` on `K`. -/
def position (K : Type u) [Category.{v} K] (r : ℕ) : Join K (Fin (r + 1)) ⥤ Fin (r + 1) where
  obj z := match z with
    | .left _ => 0
    | .right j => j
  map {a b} f := homOfLE (by
    cases f with
    | left a b g => exact le_rfl
    | right a b g => exact leOfHom g
    | edge c d => exact Fin.zero_le _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The transformation that moves every object to its position in `[r]`. -/
def toPosition (K : Type u) [Category.{v} K] (r : ℕ) :
    𝟭 (Join K (Fin (r + 1))) ⟶ position K r ⋙ Join.inclRight K (Fin (r + 1)) where
  app z := match z with
    | .left a => Join.edge a _
    | .right _ => 𝟙 _
  naturality z z' _ := (hom_right_subsingleton z ((position K r).obj z')).elim _ _

/-- The map on the cone at the vertex `0` of the positions. -/
theorem inclZero_comp_position (K : Type u) [Category.{v} K] (r : ℕ) :
    inclZero K r ⋙ position K r ⋙ Join.inclRight K (Fin (r + 1)) =
      position K 0 ⋙ Join.inclRight K (Fin 1) ⋙ inclZero K r :=
  functor_ext_right _ _ (fun _ ↦ 0) (fun z ↦ by rcases z with a | j <;> rfl)
    fun z ↦ by rcases z with a | j <;> rfl

/-- A chain all of whose objects lie in `K` comes from `K`. -/
theorem exists_comp_inclLeft_eq {d : ℕ} (x : ComposableArrows (Join K (Fin (r + 1))) d)
    (h : ∀ i, ∃ a, x.obj i = .left a) :
    ∃ y : ComposableArrows K d, y ⋙ Join.inclLeft K (Fin (r + 1)) = x := by
  choose a ha using h
  let L := Join.inclLeft K (Fin (r + 1))
  let y : ComposableArrows K d :=
    { obj := a
      map := fun {i i'} f ↦ L.preimage (eqToHom (ha i).symm ≫ x.map f ≫ eqToHom (ha i'))
      map_id := fun i ↦ L.map_injective (by
        simp only [L, Functor.map_preimage, CategoryTheory.Functor.map_id, Category.id_comp]
        exact eqToHom_trans _ _)
      map_comp := fun f g ↦ L.map_injective (by
        simp only [L, Functor.map_preimage, Functor.map_comp, Category.assoc]
        erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]) }
  exact ⟨y, CategoryTheory.Functor.ext (fun i ↦ (ha i).symm) fun i i' f ↦ by simp [y, L]⟩

/-- A chain of `K` is determined by its image. -/
theorem comp_inclLeft_injective {d : ℕ} {x y : ComposableArrows K d}
    (h : x ⋙ Join.inclLeft K (Fin (r + 1)) = y ⋙ Join.inclLeft K (Fin (r + 1))) : x = y := by
  have ho : ∀ i, x.obj i = y.obj i := fun i ↦ Join.left.inj (Functor.congr_obj h i)
  refine CategoryTheory.Functor.ext ho fun i i' f ↦
    (Join.inclLeft K (Fin (r + 1))).map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom h f

end Move

/-! ### The criteria -/

variable {K D : Type u} [Category.{v} K] [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D}

/-- **Colimit cones in a fibre** (Lurie, *Higher topos theory*, Proposition 4.3.1.10).  A cone in
the fibre over `s` of a coCartesian fibration over a nerve is a colimit cone over it if its
transport along every morphism out of `s` is a colimit cone in the fibre at the end. -/
theorem isColimitOver_of_fibre (hp : IsCoCartesianFibration p)
    {F : nerve (Join K (Fin 1)) ⟶ X} {s : D} (hF : F ≫ p = SSet.const (nerveEquiv.symm s))
    (htr : ∀ (t : D) (φ : s ⟶ t) (H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X),
      (∀ v, IsCoCartesianEdge p (component H v)) → atEnd 0 H = F →
      H ≫ p = leftHomotopy ((Functor.const (Join K (Fin 1))).map φ) →
      ∀ F₁ : nerve (Join K (Fin 1)) ⟶ (fibre p (nerveEquiv.symm t) : SSet.{max u v}),
        F₁ ≫ (fibre p _).ι = atEnd 1 H →
          IsColimitOver (Limits.terminal.from (fibre p (nerveEquiv.symm t) : SSet.{max u v})) F₁) :
    IsColimitOver p F := by
  refine isColimitOver_of_transport_fibre hp fun H s' F' hH₀ hH hH₁ ↦ ?_
  obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective s'
  obtain ⟨α, hα⟩ := exists_eq_leftHomotopy (F := (Functor.const (Join K (Fin 1))).obj s)
    (F' := (Functor.const (Join K (Fin 1))).obj t) (H ≫ p) (by
      rw [nerveMap_const, ← hF, ← hH₀]
      rfl) (by
      rw [nerveMap_const]
      refine (congrArg (· ≫ p) hH₁).trans ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (F' ≫ ·) (fibre_ι_comp p _)).trans (comp_const _ _))
  have hφ : α = (Functor.const (Join K (Fin 1))).map (α.app (.right 0)) := by
    ext z
    have e := α.naturality ((toPosition K 0).app z)
    obtain hz : (position K 0).obj z = 0 := Subsingleton.elim (α := Fin 1) _ _
    change 𝟙 s ≫ α.app (.right ((position K 0).obj z)) = α.app z ≫ 𝟙 t at e
    refine (Category.comp_id _).symm.trans (e.symm.trans ((Category.id_comp _).trans ?_))
    rw [hz]
    rfl
  exact htr t _ H hH hH₀ (hα.trans (congrArg leftHomotopy hφ)) F' hH₁.symm

/-- The homotopy of cones in the base that moves a cone to its apex. -/
abbrev toApex (γ : Join K (Fin 1) ⥤ D) : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ nerve D :=
  leftHomotopy (Functor.whiskerRight (toPosition K 0) γ)

/-- The end of the homotopy to the apex is constant. -/
theorem atEnd_one_toApex (γ : Join K (Fin 1) ⥤ D) :
    atEnd 1 (toApex γ) = SSet.const (nerveEquiv.symm (γ.obj (.right 0))) := by
  rw [atEnd_one_leftHomotopy, ← nerveMap_const]
  refine congrArg nerveMap ((congrArg (· ⋙ γ) (functor_ext_right _
    ((Functor.const _).obj (Join.right 0)) (fun _ ↦ 0)
      (fun z ↦ congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)) fun _ ↦ rfl)).trans ?_)
  exact CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq (γ.map_id _)

/-- **Colimit cones move back from the apex** (Lurie, *Higher topos theory*,
Proposition 4.3.1.9).  A cone over `γ` is a colimit cone over a coCartesian fibration when its
transport to the fibre over the apex of `γ` is one. -/
theorem isColimitOver_of_toApex (hp : IsCoCartesianFibration p) (γ : Join K (Fin 1) ⥤ D)
    {H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X} (hH : ∀ v, IsCoCartesianEdge p (component H v))
    (hHp : H ≫ p = toApex γ) (hend : IsColimitOver p (atEnd 1 H)) :
    IsColimitOver p (atEnd 0 H) := by
  have := hp.1
  intro r f w hfw hf
  obtain ⟨Φ, rfl⟩ := (⟨functorOfNerveMap w, nerveMap_functorOfNerveMap w⟩ : ∃ Φ, nerveMap Φ = w)
  have hw : inclZero K (r + 1) ⋙ Φ = γ := nerveMap_injective
    ((congrArg (toRim r ≫ ·) hfw.symm).trans ((congrArg (· ≫ p) hf).trans
      ((congrArg (atEnd 0) hHp).trans (atEnd_zero_leftHomotopy _))))
  let α := Functor.whiskerRight (toPosition K (r + 1)) Φ
  have hα : leftHomotopy (Functor.whiskerLeft (inclZero K (r + 1)) α) = toApex γ := by
    subst hw
    refine leftHomotopy_congr rfl (congrArg (· ⋙ Φ) (inclZero_comp_position K (r + 1))) fun z ↦ ?_
    have hT := congrArg (fun A ↦ A.obj z) (inclZero_comp_position K (r + 1))
    have key : ∀ {b b' : Join K (Fin (r + 2))} (g : (inclZero K (r + 1)).obj z ⟶ b)
        (g' : (inclZero K (r + 1)).obj z ⟶ b') (i : Fin (r + 2)), b' = .right i → b = b' →
        HEq (Φ.map g) (Φ.map g') := by
      intro b b' g g' i hi hb
      subst hb hi
      rw [(hom_right_subsingleton _ i).elim g g']
    exact key _ _ 0
      (by rcases z with a | j <;> rfl) hT
  refine exists_extension_of_homotopy hp hH f (nerveMap Φ) hfw hf (leftHomotopy α)
    (atEnd_zero_leftHomotopy α) (by rw [whiskerLeft_comp_leftHomotopy, hα, hHp]) (fun e he hpe ↦ ?_)
    fun f₁ hf₁ hf₁H ↦ hend r f₁ _ hf₁ hf₁H
  refine he.invStruct_of_degenerate (hpe.trans (component_leftHomotopy_eq_σ α _ ?_ rfl))
  exact heq_of_eq (Φ.map_id _)

/-- The homotopy to the apex is constant at the apex. -/
theorem lift_apex_toApex (γ : Join K (Fin 1) ⥤ D) :
    lift (𝟙 Δ[1]) (const (nerveEquiv.symm (Join.right 0) : (nerve (Join K (Fin 1))) _⦋0⦌)) ≫
      toApex γ = const (nerveEquiv.symm (γ.obj (Join.right 0))) := by
  let α := Functor.whiskerRight (toPosition K 0) γ
  let z : Join K (Fin 1) := Join.right 0
  refine SSet.yonedaEquiv.injective
    ((component_leftHomotopy_eq_σ α z (heq_of_eq (γ.map_id _)) rfl).trans
      ((congrArg ((nerve D).σ 0) (ComposableArrows.ext₀ rfl :
        (nerveMap ((position K 0 ⋙ Join.inclRight K (Fin (0 + 1))) ⋙ γ)).app (op ⦋0⦌)
          (nerveEquiv.symm z) = nerveEquiv.symm (γ.obj z))).trans ?_))
  exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ (nerve D).map θ.op _) (Subsingleton.elim _ _)

/-- A cone in the fibre over the apex of `γ`, with a coCartesian homotopy on the diagram, is the
end of a coCartesian homotopy of cones to the apex. -/
theorem exists_homotopy_toApex [InnerFibration p] (γ : Join K (Fin 1) ⥤ D)
    {l : Δ[1] ⊗ nerve K ⟶ X}
    (hlp : l ≫ p = Δ[1] ◁ nerveMap (Join.inclLeft K (Fin 1)) ≫ toApex γ)
    (hl : ∀ k, IsCoCartesianEdge p (component l k)) {F₁ : nerve (Join K (Fin 1)) ⟶ X}
    (hF₁p : F₁ ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))))
    (hF₁d : nerveMap (Join.inclLeft K (Fin 1)) ≫ F₁ = atEnd 1 l) :
    ∃ H : Δ[1] ⊗ nerve (Join K (Fin 1)) ⟶ X, H ≫ p = toApex γ ∧ atEnd 1 H = F₁ ∧
      Δ[1] ◁ nerveMap (Join.inclLeft K (Fin 1)) ≫ H = l ∧
        ∀ v, IsCoCartesianEdge p (component H v) := by
  let J : SSet.{max u v} := nerve (Join K (Fin 1))
  let L : nerve K ⟶ J := nerveMap (Join.inclLeft K (Fin 1))
  let v : J _⦋0⦌ := nerveEquiv.symm (Join.right 0)
  let x : X _⦋0⦌ := F₁.app _ v
  have hx : p.app _ x = nerveEquiv.symm (γ.obj (.right 0)) :=
    (congrArg (fun ψ : J ⟶ _ ↦ ψ.app _ v) hF₁p).trans (ComposableArrows.ext₀ rfl)
  let A₀ : (Δ[1] ⊗ J : SSet.{max u v}).Subcomplex := Subcomplex.range (lift (𝟙 Δ[1]) (const v))
  let φ : PUnit.{1} → ((Δ[1] ⊗ nerve K : SSet.{max u v}) ⟶ Δ[1] ⊗ J) := fun _ ↦ Δ[1] ◁ L
  have hdisj : ∀ m (y : (Δ[1] ⊗ nerve K : SSet.{max u v}).obj m),
      (φ ⟨⟩).app m y ∉ A₀.obj m := by
    rintro m ⟨s, z⟩ ⟨s', h⟩
    exact absurd (congrArg (fun z : ComposableArrows (Join K (Fin 1)) _ ↦ z.obj 0)
      (Prod.ext_iff.1 h).2) nofun
  have hA₀p : (const x : (A₀ : SSet.{max u v}) ⟶ X) ≫ p = A₀.ι ≫ toApex γ := by
    rw [← cancel_epi (Subcomplex.toRange (lift (𝟙 Δ[1]) (const v))), Subcomplex.toRange_ι_assoc,
      lift_apex_toApex, ← Category.assoc, comp_const, const_comp, hx]
  obtain ⟨E, hEA, hEφ, hEp⟩ := exists_glue_family A₀ φ (const x) (fun _ ↦ l) p (toApex γ)
    hA₀p (fun _ ↦ hlp) (fun _ m y hy ↦ absurd hy (hdisj m y))
    (fun i i' m y y' _ h ↦ by
      obtain ⟨hs, hz⟩ := Prod.ext_iff.1 h
      rw [show y = y' from Prod.ext hs (comp_inclLeft_injective hz)])
  let A : J.Subcomplex := Subcomplex.range (const v : (Δ[0] : SSet.{max u v}) ⟶ J) ⊔ Subcomplex.range L
  have hAT : ∀ m (y : (Δ[1] : SSet.{max u v}).obj m × (A : SSet.{max u v}).obj m),
      ((y.1, y.2.1) : (Δ[1] ⊗ J : SSet.{max u v}).obj m) ∈
        (A₀ ⊔ ⨆ i, Subcomplex.range (φ i)).obj m := by
    rintro m ⟨s, z, hz | hz⟩
    · obtain ⟨c, rfl⟩ := hz
      exact Or.inl ⟨s, rfl⟩
    · obtain ⟨z, rfl⟩ := hz
      exact Or.inr (le_iSup (fun i ↦ Subcomplex.range (φ i)) ⟨⟩ m ⟨(s, z), rfl⟩)
  let g : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ X := Subcomplex.lift (Δ[1] ◁ A.ι) (by
    rintro m _ ⟨y, rfl⟩
    exact hAT m y) ≫ E
  have hgL : ∀ m s (z : (nerve K).obj m) hz, g.app m (s, ⟨L.app m z, hz⟩) = l.app m (s, z) :=
    fun m s z _ ↦ congrArg (fun ψ : Δ[1] ⊗ nerve K ⟶ X ↦ ψ.app m (s, z)) (hEφ ⟨⟩)
  have hgv : ∀ m s (c : (Δ[0] : SSet.{max u v}).obj m) hc,
      g.app m (s, ⟨(const v : (Δ[0] : SSet.{max u v}) ⟶ J).app m c, hc⟩) =
        (const x : (Δ[1] : SSet.{max u v}) ⟶ X).app m s :=
    fun m s c _ ↦ congrArg (fun ψ : (A₀ : SSet.{max u v}) ⟶ X ↦ ψ.app m ⟨_, s, rfl⟩) hEA
  have hvert : ∀ b : J _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b ↦ by
    rcases hb : b.obj 0 with a | j
    · exact Or.inr ⟨nerveEquiv.symm a, ComposableArrows.ext₀ hb.symm⟩
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact Or.inl ⟨stdSimplex.obj₀Equiv.symm 0, ComposableArrows.ext₀ hb.symm⟩
  have hgc : component g ⟨v, hvert v⟩ = X.σ 0 x := by
    refine (hgv (op ⦋1⦌) _ ((Δ[0] : SSet.{max u v}).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)) _).trans ?_
    exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map θ.op x) (Subsingleton.elim _ _)
  obtain ⟨H, hHg, hH₁, hHp⟩ := exists_lift_homotopy_one (p := p) A hvert g F₁ (toApex γ)
    (by
      ext m ⟨z, hz | hz⟩
      · obtain ⟨c, rfl⟩ := hz
        exact (hgv m _ c _).trans (NatTrans.naturality_apply F₁ _ v).symm
      · obtain ⟨z, rfl⟩ := hz
        exact (hgL m _ z _).trans (congrArg (fun ψ : nerve K ⟶ X ↦ ψ.app m z) hF₁d).symm)
    (by
      ext m y
      exact congrArg (fun ψ ↦ ψ.app m ⟨(y.1, y.2.1), hAT m y⟩) hEp)
    (by rw [hF₁p]; exact (atEnd_one_toApex γ).symm)
    (fun n b _ hb ↦ by
      have hlast : b.obj (Fin.last (n + 1)) = .right 0 := by
        rcases hz : b.obj (Fin.last (n + 1)) with a | j
        · refine absurd (Or.inr ?_) hb
          obtain ⟨y, hy⟩ := exists_comp_inclLeft_eq b fun i ↦ by
            have f : b.obj i ⟶ b.obj (Fin.last (n + 1)) := b.map (homOfLE (Fin.le_last i))
            rw [hz] at f
            rcases hi : b.obj i with a' | j
            · exact ⟨a', rfl⟩
            · rw [hi] at f
              exact (Join.false_of_right_to_left f).elim
          exact ⟨y, hy⟩
        · exact congrArg Join.right (Subsingleton.elim (α := Fin 1) _ _)
      refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
      exact hgc.symm.trans (congrArg (component g)
        (Subtype.ext (map_const_eq hlast).symm :
          (⟨v, hvert v⟩ : (A : SSet.{max u v}) _⦋0⦌) = ⟨_, hvert _⟩)))
  have hHL : Δ[1] ◁ L ≫ H = l := by
    ext m ⟨s, z⟩
    exact (congrArg (fun ψ : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ X ↦
      ψ.app m (s, ⟨L.app m z, Or.inr ⟨z, rfl⟩⟩)) hHg).trans (hgL m s z _)
  refine ⟨H, hHp, hH₁, hHL, fun b ↦ ?_⟩
  rcases hb : b.obj 0 with a | j
  · let k : (nerve K) _⦋0⦌ := nerveEquiv.symm a
    obtain rfl : L.app _ k = b := ComposableArrows.ext₀ hb.symm
    rw [← component_comp, hHL]
    exact hl _
  · obtain rfl : v = b := ComposableArrows.ext₀
      (hb.trans (congrArg Join.right (Subsingleton.elim (α := Fin 1) j 0))).symm
    refine Eq.mpr (congrArg (IsCoCartesianEdge p) (?_ : component H v = X.σ 0 x))
      (isCoCartesianEdge_of_invStruct (e := X.σ 0 x) p
        ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩)
    refine Eq.trans ?_ hgc
    refine Eq.trans ?_
      (congrArg (fun ψ : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ X ↦ component ψ ⟨v, hvert v⟩) hHg)
    exact (component_comp H A.ι ⟨v, hvert v⟩).symm

/-- **Existence of colimit cones** (Lurie, *Higher topos theory*, Proposition 4.3.1.11).  A
diagram over the base of a cone `γ` has a colimit cone over `γ` if every diagram in the fibre
over the apex has a cone in that fibre that is a colimit cone over the fibration. -/
theorem exists_isColimitOver (hp : IsCoCartesianFibration p) (γ : Join K (Fin 1) ⥤ D)
    (d : nerve K ⟶ X) (hd : d ≫ p = nerveMap (Join.inclLeft K (Fin 1) ⋙ γ))
    (hcol : ∀ d₁ : nerve K ⟶ X, d₁ ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))) →
      ∃ F₁ : nerve (Join K (Fin 1)) ⟶ X,
        F₁ ≫ p = SSet.const (nerveEquiv.symm (γ.obj (.right 0))) ∧
          nerveMap (Join.inclLeft K (Fin 1)) ≫ F₁ = d₁ ∧ IsColimitOver p F₁) :
    ∃ F : nerve (Join K (Fin 1)) ⟶ X, nerveMap (Join.inclLeft K (Fin 1)) ≫ F = d ∧
      F ≫ p = nerveMap γ ∧ IsColimitOver p F := by
  have := hp.1
  let L : nerve K ⟶ nerve (Join K (Fin 1)) := nerveMap (Join.inclLeft K (Fin 1))
  obtain ⟨l, hlp, hl₀, hl⟩ := hp.exists_transport_homotopy d (Δ[1] ◁ L ≫ toApex γ) (by
    refine (atEnd_whiskerLeft 0 L _).trans ?_
    rw [atEnd_zero_leftHomotopy, hd]
    rfl)
  obtain ⟨F₁, hF₁p, hF₁d, hF₁⟩ := hcol (atEnd 1 l) (by
    refine ((Category.assoc _ _ _).trans (congrArg _ hlp)).trans ?_
    refine (atEnd_whiskerLeft 1 L _).trans ?_
    rw [atEnd_one_toApex]
    exact comp_const _ _)
  obtain ⟨H, hHp, hH₁, hHL, hH⟩ := exists_homotopy_toApex γ hlp hl hF₁p hF₁d
  refine ⟨atEnd 0 H, ?_, ?_, isColimitOver_of_toApex hp γ hH hHp
    (Eq.mpr (congrArg (IsColimitOver p) hH₁) hF₁)⟩
  · rw [← atEnd_whiskerLeft, hHL]
    exact hl₀
  · exact (Category.assoc _ _ _).trans ((congrArg _ hHp).trans (atEnd_zero_leftHomotopy _))

end InfinityCat.NerveCone
