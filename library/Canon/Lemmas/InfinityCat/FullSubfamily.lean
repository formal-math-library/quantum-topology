import Canon.InfinityCat.TStructure
import Canon.Lemmas.InfinityCat.FibrewiseEquivalenceSections
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Full subfamilies of coCartesian fibrations

Let `q : X ⟶ B` be a coCartesian fibration and `P` a set of vertices of `X` closed under the
ends of coCartesian edges, such as the objects of degree at least `n` in a family of
infinity-categories with t-exact transition maps.  The full subfamily on `P` is a coCartesian
fibration, its coCartesian edges are those of `q`, and its coCartesian sections are those of `q`
with values in `P`.  So a map of coCartesian fibrations that restricts on every fibre to an
equivalence between such subfamilies does so on coCartesian sections.

## Main results

* `InfinityCat.isCoCartesianFibration_fullSubfamily`,
  `InfinityCat.isCoCartesianEdge_of_fullSubfamily`: the subfamily.
* `InfinityCat.exists_isIso_coCartesianSections_fullSubfamily`: its coCartesian sections.
* `InfinityCat.exists_isEquivalence_sectionsWithValues`,
  `InfinityCat.isEquivalenceBetween_coCartesianSections_map`: equivalences pass to sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y B K T : SSet.{u}}

/-- A set of vertices is closed under the ends of coCartesian edges. -/
def IsPushforwardClosed (q : X ⟶ B) (P : Set (X _⦋0⦌)) : Prop :=
  ∀ e : X _⦋1⦌, IsCoCartesianEdge q e → X.δ 1 e ∈ P → X.δ 0 e ∈ P

variable {q : X ⟶ B} {P : Set (X _⦋0⦌)}

/-- The full subfamily on a pushforward closed set is a coCartesian fibration. -/
theorem isCoCartesianFibration_fullSubfamily (hq : IsCoCartesianFibration q)
    (hP : IsPushforwardClosed q P) :
    IsCoCartesianFibration ((fullSubcomplex X P).ι ≫ q) := by
  refine ⟨⟨innerFibrations.comp_mem _ _ (innerFibration_fullSubcomplex_ι P).mem hq.1.mem⟩,
    fun x f hf => ?_⟩
  obtain ⟨e, he₁, he, hce⟩ := hq.2 x.1 f hf
  have hx : X.δ 1 e ∈ P := he₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
  exact ⟨⟨e, mem_fullSubcomplex_of_edge (Edge.mk' e) hx (hP e hce hx)⟩, Subtype.ext he₁, he,
    isCoCartesianEdge_fullSubcomplex_ι_comp q P _ hce⟩

/-- An edge that is coCartesian for the full subfamily is coCartesian. -/
theorem isCoCartesianEdge_of_fullSubfamily [Quasicategory B] (hq : IsCoCartesianFibration q)
    (hP : IsPushforwardClosed q P) {e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ q) e) : IsCoCartesianEdge q e.1 := by
  have hp := isCoCartesianFibration_fullSubfamily hq hP
  have := hq.1
  have := hp.1
  obtain ⟨e₀, hsrc, he₀, hce⟩ := hq.2 (X.δ 1 e.1) (q.app _ e.1) (δ_naturality_apply q 1 _).symm
  have hx : X.δ 1 e₀ ∈ P :=
    hsrc ▸ (vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex X P : SSet.{u}).δ 1 e).2
  let e' : (fullSubcomplex X P : SSet.{u}) _⦋1⦌ :=
    ⟨e₀, mem_fullSubcomplex_of_edge (Edge.mk' e₀) hx (hP e₀ hce hx)⟩
  obtain ⟨σ, h₂, h₁, hσ⟩ := (isCoCartesianEdge_fullSubcomplex_ι_comp q P e' hce).exists_two_simplex
    e (Subtype.ext hsrc.symm) (B.σ 1 (q.app _ e₀)) (δ_comp_σ_succ_apply (i := 1) _)
    ((δ_comp_σ_self_apply (i := 1) _).trans he₀)
  -- the comparison between the two targets
  have hr : IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ q)
      ((fullSubcomplex X P : SSet.{u}).δ 0 σ) :=
    Straightening.isCoCartesianEdge_second hp σ
      (h₂.symm ▸ isCoCartesianEdge_fullSubcomplex_ι_comp q P e' hce) (h₁.symm ▸ he)
  obtain ⟨I⟩ := hr.invStruct_of_degenerate (s := B.δ 0 (q.app _ e₀)) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _)
  rw [show e.1 = X.δ 1 σ.1 from (congrArg Subtype.val h₁).symm]
  refine IsCoCartesianEdge.long_of_triangle hq.1 σ.1
    (by rw [show X.δ 2 σ.1 = e₀ from congrArg Subtype.val h₂]; exact hce) ?_
  exact isCoCartesianEdge_of_invStruct q ⟨(I.map (fullSubcomplex X P).ι).ofEq rfl⟩

variable {g : K ⊗ T ⟶ B}

/-- The coCartesian sections with all values in `P`. -/
def sectionsWithValues (q : X ⟶ B) (g : K ⊗ T ⟶ B) (P : Set (X _⦋0⦌)) :
    Set ((coCartesianSections q g : SSet.{u}) _⦋0⦌) :=
  {s | ∀ k : K _⦋0⦌, (coCartesianSectionsEval q g k).app _ s ∈ P}

/-- The value of a coCartesian section at a vertex, read from its family. -/
theorem coCartesianSectionsEval_app {d : SimplexCategoryᵒᵖ} (k : K _⦋0⦌)
    (s : (coCartesianSections q g : SSet.{u}).obj d) :
    (coCartesianSectionsEval q g k).app d s = ((ihom.ev K).app X).app d
      ((SSet.const k : (coCartesianSections q g : SSet.{u}) ⟶ K).app d s,
        (fst _ T).app d s.1) :=
  rfl

/-- The coCartesian sections of the full subfamily are the coCartesian sections with values in
`P`. -/
theorem exists_isIso_coCartesianSections_fullSubfamily [Quasicategory B]
    (hq : IsCoCartesianFibration q) (hP : IsPushforwardClosed q P) :
    ∃ ψ : (coCartesianSections ((fullSubcomplex X P).ι ≫ q) g : SSet.{u}) ⟶
        (fullSubcomplex (coCartesianSections q g : SSet.{u}) (sectionsWithValues q g P) :
          SSet.{u}),
      IsIso ψ ∧ ψ ≫ (fullSubcomplex _ (sectionsWithValues q g P)).ι ≫
          (coCartesianSections q g).ι =
        (coCartesianSections ((fullSubcomplex X P).ι ≫ q) g).ι ≫
          (ihom K).map (fullSubcomplex X P).ι ▷ T := by
  obtain ⟨ψ₀, hψ₀⟩ := exists_coCartesianSections_map (g := g) (F := (fullSubcomplex X P).ι)
    fun e he => isCoCartesianEdge_of_fullSubfamily hq hP he
  have hr : ∀ s, ψ₀.app _ s ∈ sectionsWithValues q g P := fun s k => by
    have hs : (ψ₀.app _ s).1 = ((ihom K).map (fullSubcomplex X P).ι ▷ T).app _ s.1 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψ₀ _) s
      rwa [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
    rw [coCartesianSectionsEval_app, hs]
    refine Set.mem_of_eq_of_mem ?_ ((vertex_mem_fullSubcomplex_iff _).1
      (((ihom.ev K).app (fullSubcomplex X P : SSet.{u})).app _
        ((SSet.const k : (coCartesianSections ((fullSubcomplex X P).ι ≫ q) g : SSet.{u}) ⟶ K).app
          _ s, (fst _ T).app _ s.1)).2)
    have h := NatTrans.congr_app (ihom.ev_naturality K (fullSubcomplex X P).ι) (op ⦋0⦌)
    have h' := ConcreteCategory.congr_hom h
      ((k, (fst ((ihom K).obj (fullSubcomplex X P : SSet.{u})) T).app _ s.1) :)
    simp only [const_app_zero]
    exact h'
  let ψ := Subcomplex.lift ψ₀ (range_le_fullSubcomplex ψ₀ hr)
  have hψ : ψ ≫ (fullSubcomplex _ (sectionsWithValues q g P)).ι ≫ (coCartesianSections q g).ι =
      (coCartesianSections ((fullSubcomplex X P).ι ≫ q) g).ι ≫
        (ihom K).map (fullSubcomplex X P).ι ▷ T := by
    rw [← Category.assoc, Subcomplex.lift_ι, hψ₀]
  refine ⟨ψ, ?_, hψ⟩
  have hmono : Mono ((ihom K).map (fullSubcomplex X P).ι) := inferInstance
  suffices ∀ d, Function.Bijective (ψ.app d) by
    have : ∀ d, IsIso (ψ.app d) := fun d => (isIso_iff_bijective _).2 (this d)
    exact NatIso.isIso_of_isIso_app ψ
  intro d
  refine ⟨fun a b hab => Subtype.ext (Prod.ext ?_ ?_), fun b => ?_⟩
  · refine ((mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 hmono d)) ?_
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app hψ d) a
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app hψ d) b
    exact congrArg Prod.fst ((ha.symm.trans (congrArg (fun z => z.1.1) hab)).trans hb)
  · have ha := ConcreteCategory.congr_hom (NatTrans.congr_app hψ d) a
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app hψ d) b
    have h := (ha.symm.trans (congrArg (fun z => z.1.1) hab)).trans hb
    exact (congrArg Prod.snd h :)
  obtain ⟨⟨m⟩⟩ := d
  let f : K ⊗ Δ[m] ⟶ X := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm b.1.1.1)
  have hf : ∀ y, f.app _ y ∈ P := fun y => by
    obtain ⟨k, v⟩ := y
    obtain ⟨φ, rfl⟩ : ∃ φ : ⦋0⦌ ⟶ ⦋m⦌, stdSimplex.objEquiv.symm φ = v :=
      ⟨_, stdSimplex.objEquiv.symm_apply_apply v⟩
    have h := b.2 φ k
    rw [coCartesianSectionsEval_app, show (SSet.const k :
      (coCartesianSections q g : SSet.{u}) ⟶ K).app _ ((coCartesianSections q g : SSet.{u}).map
        φ.op b.1) = k from const_app_zero k _] at h
    refine Set.mem_of_eq_of_mem ?_ h
    change ((ihom.ev K).app X).app _
      (k, (SSet.yonedaEquiv.symm b.1.1.1).app _ (stdSimplex.objEquiv.symm φ)) = _
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact congrArg (fun z => ((ihom.ev K).app X).app _ (k, z))
      (NatTrans.naturality_apply (fst ((ihom K).obj X) T) φ.op b.1.1).symm
  let f' : K ⊗ Δ[m] ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift f (range_le_fullSubcomplex f hf)
  let a : ((ihom K).obj (fullSubcomplex X P : SSet.{u})) _⦋m⦌ :=
    SSet.yonedaEquiv (MonoidalClosed.curry f')
  have ha : ((ihom K).map (fullSubcomplex X P).ι).app _ a = b.1.1.1 := by
    rw [← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right, Subcomplex.lift_ι,
      MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
  refine ⟨⟨(a, b.1.1.2), ?_, fun v e => ?_⟩, Subtype.ext (Subtype.ext ?_)⟩
  · rw [Functor.map_comp]
    refine Eq.trans ?_ b.1.2.1
    exact congrArg (((ihom K).map q).app _) ha
  · refine isCoCartesianEdge_fullSubcomplex_ι_comp q P _ ?_
    have h := b.1.2.2 v e
    change IsCoCartesianEdge q (((homVertexEquiv K X).symm (((ihom K).obj X).map v.op b.1.1.1)).app
      _ e) at h
    rw [← ha, ← NatTrans.naturality_apply] at h
    exact h
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ _) _).trans (Prod.ext ha rfl)

variable {q : Y ⟶ B} {F : X ⟶ Y} {Q : Set (Y _⦋0⦌)}

/-- The fibre of a full subfamily is a full subcategory of the fibre. -/
theorem exists_isIso_fibre_fullSubfamily (q : X ⟶ B) (P : Set (X _⦋0⦌)) (s : B _⦋0⦌) :
    ∃ θ : (fibre ((fullSubcomplex X P).ι ≫ q) s : SSet.{u}) ⟶
        (fullSubcomplex (fibre q s : SSet.{u})
          {x : (fibre q s : SSet.{u}) _⦋0⦌ | x.1 ∈ P} : SSet.{u}),
      IsIso θ ∧ θ ≫ (fullSubcomplex _ _).ι ≫ (fibre q s).ι =
        (fibre ((fullSubcomplex X P).ι ≫ q) s).ι ≫ (fullSubcomplex X P).ι := by
  let S : Set ((fibre q s : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  let a := fullSubcomplex (fibre q s : SSet.{u}) S
  let θ₀ := fibreMap (p := (fullSubcomplex X P).ι ≫ q) (q := q) (fullSubcomplex X P).ι rfl s
  let θ := Subcomplex.lift θ₀ (range_le_fullSubcomplex (P := S) θ₀ fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 x.1.2)
  let ν₀ : (a : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift (a.ι ≫ (fibre q s).ι) (range_le_fullSubcomplex _ fun x =>
      (vertex_mem_fullSubcomplex_iff (P := S) _).1 x.2)
  let ν : (a : SSet.{u}) ⟶ (fibre ((fullSubcomplex X P).ι ≫ q) s : SSet.{u}) :=
    Subcomplex.lift ν₀ (range_le_fibre _ _ _ (by
      rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, fibre_ι_comp, comp_const]))
  exact ⟨θ, ⟨ν, rfl, rfl⟩, rfl⟩

/-- An isomorphism of quasicategories is an equivalence. -/
theorem isEquivalence_of_isIso_map (f : X ⟶ Y) [IsIso f] [Quasicategory X] [Quasicategory Y] :
    IsEquivalence f :=
  ⟨inferInstance, inferInstance, inv f,
    by rw [IsIso.hom_inv_id]; exact areNaturallyEquivalent_refl _,
    by rw [IsIso.inv_hom_id]; exact areNaturallyEquivalent_refl _⟩

/-- **A map of coCartesian fibrations that restricts to equivalences between pushforward closed
full subcategories of the fibres, and keeps their coCartesian edges, restricts to an equivalence
between the coCartesian sections with values in them.** -/
theorem exists_isEquivalence_sectionsWithValues [Quasicategory B] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → X.δ 1 e ∈ P → IsCoCartesianEdge q (F.app _ e))
    (hP : IsPushforwardClosed (F ≫ q) P) (hQ : IsPushforwardClosed q Q)
    (hfib : ∀ s, IsEquivalenceBetween (fibreMap F (rfl : F ≫ q = F ≫ q) s)
      {x | x.1 ∈ P} {y | y.1 ∈ Q}) :
    ∃ G : (fullSubcomplex (coCartesianSections (F ≫ q) g : SSet.{u})
          (sectionsWithValues (F ≫ q) g P) : SSet.{u}) ⟶
        (fullSubcomplex (coCartesianSections q g : SSet.{u}) (sectionsWithValues q g Q) :
          SSet.{u}),
      G ≫ (fullSubcomplex _ _).ι ≫ (coCartesianSections q g).ι =
        (fullSubcomplex _ _).ι ≫ (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T ∧
      IsEquivalence G := by
  have hFPQ : ∀ x ∈ P, F.app _ x ∈ Q := by
    suffices ∀ s (x : (fibre (F ≫ q) s : SSet.{u}) _⦋0⦌), x.1 ∈ P → F.app _ x.1 ∈ Q from
      fun x hx => this ((F ≫ q).app _ x) ⟨x, (vertex_mem_fibre_iff _ _ _).2 rfl⟩ hx
    intro s x hx
    obtain ⟨G, hG, -⟩ := hfib s
    let S : Set ((fibre (F ≫ q) s : SSet.{u}) _⦋0⦌) := {y | y.1 ∈ P}
    let x' : (fullSubcomplex (fibre (F ≫ q) s : SSet.{u}) S : SSet.{u}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hG _) x'
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at he
    exact Set.mem_of_eq_of_mem (congrArg Subtype.val he).symm
      ((vertex_mem_fullSubcomplex_iff _).1 (G.app _ x').2)
  let F' : (fullSubcomplex X P : SSet.{u}) ⟶ (fullSubcomplex Y Q : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex X P).ι ≫ F) (range_le_fullSubcomplex _ fun x =>
      hFPQ _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hp' := isCoCartesianFibration_fullSubfamily hp hP
  have hq' := isCoCartesianFibration_fullSubfamily hq hQ
  have he : F' ≫ (fullSubcomplex Y Q).ι ≫ q = (fullSubcomplex X P).ι ≫ F ≫ q := rfl
  have hF' : ∀ e, IsCoCartesianEdge (F' ≫ (fullSubcomplex Y Q).ι ≫ q) e →
      IsCoCartesianEdge ((fullSubcomplex Y Q).ι ≫ q) (F'.app _ e) := fun e he' =>
    isCoCartesianEdge_fullSubcomplex_ι_comp q Q _
      (hF _ (isCoCartesianEdge_of_fullSubfamily hp hP (he ▸ he'))
        ((vertex_mem_fullSubcomplex_iff _).1 ((fullSubcomplex X P : SSet.{u}).δ 1 e).2))
  have := hq'.1
  have := hp'.1
  have := hq.1
  have := hp.1
  have hfib' : ∀ s, IsEquivalence (fibreMap F'
      (rfl : F' ≫ (fullSubcomplex Y Q).ι ≫ q = F' ≫ (fullSubcomplex Y Q).ι ≫ q) s) := fun s => by
    obtain ⟨G, hG, hGe⟩ := hfib s
    obtain ⟨θP, hθP, hθP'⟩ := exists_isIso_fibre_fullSubfamily (F ≫ q) P s
    obtain ⟨θQ, hθQ, hθQ'⟩ := exists_isIso_fibre_fullSubfamily q Q s
    have h : fibreMap F'
        (rfl : F' ≫ (fullSubcomplex Y Q).ι ≫ q = F' ≫ (fullSubcomplex Y Q).ι ≫ q) s ≫ θQ =
          θP ≫ G := by
      refine (cancel_mono (fullSubcomplex (fibre q s : SSet.{u}) _).ι).1
        ((cancel_mono (fibre q s).ι).1 ?_)
      simp only [Category.assoc]
      refine ((congrArg (fibreMap F' rfl s ≫ ·) hθQ').trans ?_).trans
        (congrArg (θP ≫ ·) (congrArg (· ≫ (fibre q s).ι) hG).symm)
      refine Eq.trans ?_ (congrArg (· ≫ F) hθP').symm
      rfl
    exact (isEquivalence_of_isIso_map θQ).of_comp_right
      (h ▸ (isEquivalence_of_isIso_map θP).comp hGe)
  obtain ⟨Φ', hΦ'⟩ := exists_coCartesianSections_map (g := g) hF'
  have hΦe := isEquivalence_coCartesianSections_map hq' (he ▸ hp') hF' hfib' hΦ'
  obtain ⟨ψP, hψP, hψP'⟩ :=
    exists_isIso_coCartesianSections_fullSubfamily (g := g) hp hP
  obtain ⟨ψQ, hψQ, hψQ'⟩ :=
    exists_isIso_coCartesianSections_fullSubfamily (g := g) hq hQ
  have := quasicategory_coCartesianSections_of_innerFibration ((fullSubcomplex X P).ι ≫ F ≫ q) g
  have := quasicategory_coCartesianSections_of_innerFibration ((fullSubcomplex Y Q).ι ≫ q) g
  have := quasicategory_coCartesianSections_of_innerFibration (F ≫ q) g
  have := quasicategory_coCartesianSections_of_innerFibration q g
  refine ⟨inv ψP ≫ Φ' ≫ ψQ, ?_, (isEquivalence_of_isIso_map _).comp
    (hΦe.comp (isEquivalence_of_isIso_map _))⟩
  rw [Category.assoc, IsIso.inv_comp_eq]
  refine (Category.assoc _ _ _).trans ((congrArg (Φ' ≫ ·) hψQ').trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ (ihom K).map F ▷ T) hψP').symm
  refine (congrArg (· ≫ (ihom K).map (fullSubcomplex Y Q).ι ▷ T) hΦ').trans ?_
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← comp_whiskerRight, ← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- A map of coCartesian sections induced by such a map of coCartesian fibrations restricts to an
equivalence between the sections with values in the full subcategories. -/
theorem isEquivalenceBetween_coCartesianSections_map [Quasicategory B] [Quasicategory T]
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → X.δ 1 e ∈ P → IsCoCartesianEdge q (F.app _ e))
    (hP : IsPushforwardClosed (F ≫ q) P) (hQ : IsPushforwardClosed q Q)
    (hfib : ∀ s, IsEquivalenceBetween (fibreMap F (rfl : F ≫ q = F ≫ q) s)
      {x | x.1 ∈ P} {y | y.1 ∈ Q})
    {Φ : (coCartesianSections (F ≫ q) g : SSet.{u}) ⟶ coCartesianSections q g}
    (hΦ : Φ ≫ (coCartesianSections q g).ι =
      (coCartesianSections (F ≫ q) g).ι ≫ (ihom K).map F ▷ T) :
    IsEquivalenceBetween Φ (sectionsWithValues (F ≫ q) g P) (sectionsWithValues q g Q) := by
  obtain ⟨G, hG, hGe⟩ := exists_isEquivalence_sectionsWithValues (g := g) hq hp hF hP hQ hfib
  refine ⟨G, (cancel_mono (coCartesianSections q g).ι).1 ?_, hGe⟩
  rw [Category.assoc, Category.assoc, hΦ]
  exact hG

end InfinityCat
