import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Families extended from an initial object

For a map `p : X ⟶ N(D)` out of a quasicategory, a family of objects over the initial object of
`J` extends to a family over `N(J)` with all edges coCartesian, extending one given on a part of
the parameters, as soon as the arrows out of the initial object have coCartesian lifts: the
relative left Kan extension from a point (Lurie, *Higher topos theory*, Proposition 4.3.2.15).
Moving such a family along a homotopy with coCartesian components keeps its edges coCartesian.

## Main results

* `InfinityCat.exists_family_of_isInitial`: the extension.
* `InfinityCat.isCoCartesianEdge_app_of_homotopy`: the edges at the end of a homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Whiskering a monomorphism on the left gives a monomorphism. -/
theorem mono_whiskerLeft_of_mono (J : SSet.{u}) {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    Mono (J ◁ i) := by
  refine ⟨fun g g' e => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · simpa using congrArg (· ≫ fst J L) e
  · exact (cancel_mono i).1 (by simpa using congrArg (· ≫ snd J L) e)

/-- A homotopy with coCartesian components sends an edge to a coCartesian edge at its end if it
does so at its start. -/
theorem isCoCartesianEdge_app_of_homotopy {B X : SSet.{u}} {D : Type u} [Category.{0} D]
    {p : X ⟶ nerve D} (hp : InnerFibration p)
    (G : B ⊗ Δ[1] ⟶ X)
    (hG : ∀ z : B _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ G)))
    (c : B _⦋1⦌) (h₀ : IsCoCartesianEdge p ((ι₀ ≫ G).app _ c)) :
    IsCoCartesianEdge p ((ι₁ ≫ G).app _ c) := by
  have hcomp : ∀ z : B _⦋0⦌,
      IsCoCartesianEdge p (G.app _ (B.σ 0 z, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := fun z => by
    rw [← component_eq_app_σ]
    exact hG z
  have hdiag : IsCoCartesianEdge p (G.app _ (c, yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) := by
    rw [← δ_one_cylinderUpper, δ_naturality_apply]
    refine IsCoCartesianEdge.long_of_triangle hp _ ?_ ?_
    · rw [← δ_naturality_apply, δ_two_cylinderUpper]
      exact h₀
    · rw [← δ_naturality_apply, δ_zero_cylinderUpper]
      exact hcomp _
  change IsCoCartesianEdge p (G.app _ ((ι₁ : B ⟶ _).app _ c))
  rw [← δ_zero_cylinderLower, δ_naturality_apply]
  refine IsCoCartesianEdge.of_triangle hp _ ?_ ?_
  · rw [← δ_naturality_apply, δ_two_cylinderLower]
    exact hcomp _
  · rw [← δ_naturality_apply, δ_one_cylinderLower]
    exact hdiag

/-- When a family over a nerve is joined to its constant value at the initial object by coCartesian
edges, it sends the arrows out of the initial object to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_contraction {X L : SSet.{u}} {J D : Type u} [Category.{0} J]
    [Category.{0} D] [Quasicategory X] {p : X ⟶ nerve D} {j₀ : J}
    (h₀ : IsInitial j₀) {w : nerve J ⊗ L ⟶ X} {x : L ⟶ X}
    (G : (nerve J ⊗ L) ⊗ Δ[1] ⟶ X) (hG₀ : ι₀ ≫ G = snd _ _ ≫ x) (hG₁ : ι₁ ≫ G = w)
    (hG : ∀ z : (nerve J ⊗ L) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const z) (𝟙 Δ[1]) ≫ G)))
    (j : J) (l : L _⦋0⦌) :
    IsCoCartesianEdge p
      (w.app _ (((nerve.edgeMk (h₀.to j)).edge, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌)) := by
  have hp := innerFibration_of_quasicategory_nerve p
  subst hG₁
  refine isCoCartesianEdge_app_of_homotopy hp G hG _ ?_
  rw [hG₀]
  change IsCoCartesianEdge p (x.app _ (L.σ 0 l))
  rw [σ_naturality_apply]
  exact isCoCartesianEdge_σ_zero hp _

variable {J D : Type u} [Category.{0} J] [Category.{0} D] {X L : SSet.{u}} {p : X ⟶ nerve D}
  {j₀ : J}

/-- A family that sends the arrows out of the initial object to coCartesian edges sends all of
them to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isInitial [Quasicategory X] (h₀ : IsInitial j₀)
    (w : nerve J ⊗ L ⟶ X) (l : L _⦋0⦌)
    (hw : ∀ j : J, IsCoCartesianEdge p
      (w.app _ (((nerve.edgeMk (h₀.to j)).edge, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌)))
    (e : (nerve J) _⦋1⦌) :
    IsCoCartesianEdge p (w.app _ ((e, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌)) := by
  obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective (C := J) e
  let s := (Classical.choice ((nerve.nonempty_compStruct_iff (C := J)
    (h₀.to a) g (h₀.to b)).2 (h₀.hom_ext _ _))).map
      (CartesianMonoidalCategory.lift (𝟙 (nerve J)) (SSet.const l) ≫ w)
  have key : ∀ f : (nerve J) _⦋1⦌,
      (CartesianMonoidalCategory.lift (𝟙 (nerve J)) (SSet.const l) ≫ w).app _ f =
        w.app _ ((f, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌) := fun f =>
    congrArg (w.app _) (Prod.ext rfl (SSet.const_app_one_eq_σ l f))
  refine (congrArg (IsCoCartesianEdge p) (s.d₀.trans (key _))).mp (IsCoCartesianEdge.of_triangle
    (innerFibration_of_quasicategory_nerve p) s.simplex
    ((congrArg (IsCoCartesianEdge p) (s.d₂.trans (key _))).mpr (hw a))
    ((congrArg (IsCoCartesianEdge p) (s.d₁.trans (key _))).mpr (hw b)))

/-- A family of objects over the initial object extends to a family with all edges coCartesian,
with any such extension prescribed on a part of the parameters. -/
theorem exists_family_of_isInitial [Quasicategory X] (h₀ : IsInitial j₀)
    (f : nerve J ⟶ nerve D) (A : L.Subcomplex) (x : L ⟶ X)
    (hx : x ≫ p = SSet.const (f.app (op ⦋0⦌) (nerveEquiv.symm j₀)))
    (s : nerve J ⊗ (A : SSet.{u}) ⟶ X) (hs : s ≫ p = fst _ _ ≫ f)
    (hsx : atInitial j₀ _ ≫ s = A.ι ≫ x)
    (hs₀ : ∀ (j : J) (l : (A : SSet.{u}) _⦋0⦌), IsCoCartesianEdge p
      (s.app _ (((nerve.edgeMk (h₀.to j)).edge, (A : SSet.{u}).σ 0 l) :
        (nerve J ⊗ (A : SSet.{u})) _⦋1⦌)))
    (hlift : ∀ (y : X _⦋0⦌) (j : J), p.app _ y = f.app (op ⦋0⦌) (nerveEquiv.symm j₀) →
      ∃ e : X _⦋1⦌, X.δ 1 e = y ∧ p.app _ e = f.app (op ⦋1⦌) (nerve.edgeMk (h₀.to j)).edge ∧
        IsCoCartesianEdge p e) :
    ∃ w : nerve J ⊗ L ⟶ X, w ≫ p = fst _ _ ≫ f ∧ nerve J ◁ A.ι ≫ w = s ∧
      atInitial j₀ L ≫ w = x ∧
      ∀ (e : (nerve J) _⦋1⦌) (l : L _⦋0⦌),
        IsCoCartesianEdge p (w.app _ ((e, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌)) := by
  let z₀ : (nerve J) _⦋0⦌ := nerveEquiv.symm j₀
  have hp : InnerFibration p := innerFibration_of_quasicategory_nerve _
  let f₁ := nerve J ◁ A.ι
  let f₂ := atInitial j₀ L
  have : Mono f₁ := mono_whiskerLeft_of_mono _ _
  have : Mono f₂ := mono_of_mono_fac (lift_snd (SSet.const z₀ : L ⟶ nerve J) (𝟙 L))
  obtain ⟨u, hu₁, hu₂⟩ := exists_map_on_union f₁ f₂ s x fun Δ a b e => by
    have e₁ : a.1 = (SSet.const z₀ : L ⟶ nerve J).app Δ b := congrArg Prod.fst e
    have e₂ : a.2.1 = b := congrArg Prod.snd e
    have ha : a = (atInitial j₀ (A : SSet.{u})).app Δ a.2 := Prod.ext e₁ rfl
    rw [ha, ← e₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hsx Δ) a.2
  let U : (nerve J ⊗ L).Subcomplex := Subcomplex.range f₁ ⊔ Subcomplex.range f₂
  let g₀ : (U : SSet.{u}) ⊗ Δ[1] ⟶ nerve J ⊗ L := U.ι ▷ Δ[1] ≫ familyContraction h₀ L
  have hg : Subcomplex.range g₀ ≤ U := by
    rintro Δ _ ⟨⟨⟨z, hz⟩, e⟩, rfl⟩
    rcases hz with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl ⟨((initialContraction h₀).app Δ (a.1, e), a.2), rfl⟩
    · exact Or.inr ⟨b, Prod.ext (initialContraction_app_const h₀ e
          ((SSet.const z₀ : L ⟶ nerve J).app Δ b)).symm rfl⟩
  have hproj : ∀ {Δ : SimplexCategoryᵒᵖ} (z : (U : SSet.{u}).obj Δ),
      p.app Δ (u.app Δ z) = f.app Δ z.1.1 := by
    rintro Δ ⟨z, hz'⟩
    rcases (id hz') with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (congrArg (p.app Δ) (hu₁ Δ a hz')).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs Δ) a)
    · exact (congrArg (p.app Δ) (hu₂ Δ b hz')).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hx Δ) b).trans
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (SSet.const_comp z₀ f : (SSet.const z₀ : L ⟶ _) ≫ f = _) Δ) b).symm)
  refine (exists_extension_of_isInitial (p := p) h₀ U (fst _ _ ≫ f) x u
    (Subcomplex.lift g₀ hg ≫ u) ?_ ?_ ?_ ?_ ?_ ?_).elim fun w hw => ?_
  rotate_left 6
  · obtain ⟨G, hw₁, hw₂, -, -, hG₀, hG₁, hG⟩ := hw
    refine ⟨w, hw₂, ?_, ?_, fun e l => isCoCartesianEdge_app_of_isInitial h₀ w l
      (fun j => isCoCartesianEdge_app_of_contraction h₀ G hG₀ hG₁ hG j l) e⟩
    · ext Δ a
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw₁ Δ) ⟨_, Or.inl ⟨a, rfl⟩⟩).trans
        (hu₁ Δ a _)
    · ext Δ b
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw₁ Δ) ⟨_, Or.inr ⟨b, rfl⟩⟩).trans
        (hu₂ Δ b _)
  · exact hx.trans ((SSet.const_comp z₀ f).symm.trans (lift_fst_assoc _ _ f).symm)
  · ext Δ z
    exact hproj ((Subcomplex.lift g₀ hg).app Δ z)
  · have e : (ι₀ : (U : SSet.{u}) ⟶ _) ≫ Subcomplex.lift g₀ hg =
        U.ι ≫ snd _ _ ≫ Subcomplex.lift f₂ (le_sup_right : Subcomplex.range f₂ ≤ U) := by
      refine (cancel_mono U.ι).1 ?_
      simp only [Category.assoc, Subcomplex.lift_ι]
      exact (ι₀_comp_assoc _ _).trans (congrArg (U.ι ≫ ·) (ι₀_familyContraction h₀))
    have e' : Subcomplex.lift f₂ (le_sup_right : Subcomplex.range f₂ ≤ U) ≫ u = x := by
      ext Δ b
      exact hu₂ Δ b _
    rw [← Category.assoc, e, Category.assoc, Category.assoc, e']
  · have e : (ι₁ : (U : SSet.{u}) ⟶ _) ≫ Subcomplex.lift g₀ hg = 𝟙 _ := by
      refine (cancel_mono U.ι).1 ?_
      simp only [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      exact (ι₁_comp_assoc _ _).trans
        ((congrArg (U.ι ≫ ·) (ι₁_familyContraction h₀)).trans (Category.comp_id _))
    rw [← Category.assoc, e, Category.id_comp]
  · rintro ⟨k, hk⟩
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨a, l⟩ := k
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective a
    have key : ((Subcomplex.lift g₀ hg).app _ (SSet.yonedaEquiv (CartesianMonoidalCategory.lift
        (SSet.const (⟨(nerveEquiv.symm n, l), hk⟩ : (U : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1])))).1 =
        (((nerve.edgeMk (h₀.to n)).edge, L.σ 0 l) : (nerve J ⊗ L) _⦋1⦌) := by
      rw [← component_familyContraction h₀ n l, SSet.yonedaEquiv_comp]
      rfl
    rw [SSet.yonedaEquiv_comp]
    rcases hk with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hl : b.2.1 = l := congrArg Prod.snd hb
      subst hl
      refine (congrArg (IsCoCartesianEdge _) ?_).mp (hs₀ n b.2)
      refine (hu₁ _ _ (Or.inl ⟨_, rfl⟩)).symm.trans (congrArg (u.app _) (Subtype.ext ?_))
      exact key.symm
    · have hl : b = l := congrArg Prod.snd hb
      have hn : j₀ = n := nerveEquiv.symm.injective (congrArg Prod.fst hb)
      subst hl hn
      refine (congrArg (IsCoCartesianEdge _) ?_).mp
        (isCoCartesianEdge_σ_zero hp (x.app _ b))
      refine (σ_naturality_apply x 0 b).symm.trans
        ((hu₂ _ _ (Or.inr ⟨L.σ 0 b, rfl⟩)).symm.trans (congrArg (u.app _) (Subtype.ext ?_)))
      rw [key, IsInitial.to_self, nerve.edgeMk_id]
      exact Prod.ext (SSet.σ_naturality_apply (SSet.const z₀ : L ⟶ nerve J) 0 b) rfl
  · intro j l _
    exact hlift (x.app _ l) j ((ConcreteCategory.congr_hom (NatTrans.congr_app hx _) l).trans
      (congrArg (fun g => (nerve D).map (Quiver.Hom.op g) _)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ (𝟙 _))) |>.trans
          (Functor.map_id_apply (nerve D) _ _))

end InfinityCat
