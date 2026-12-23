import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.OverSliceSquare
import Canon.Lemmas.InfinityCat.Slice

/-!
# Fibre products over a corepresented left fibration

Let `T : D ⟶ S` be an equivalence of infinity-categories and `p : X ⟶ S` a left fibration
corepresented by a vertex over `T d`.  Fibre products over `X` of left fibrations corepresented by
vertices that receive edges over the images of `d ⟶ a` and `d ⟶ b` are corepresented as soon as
those of left fibrations corepresented in the slice under `d` by these two arrows are, and over
the image of the same vertex, whose projections come from the slices.

## Main results

* `SSet.leftFibrations.exists_invertible_of_lifts`: two lifts of an edge with a common source.
* `InfinityCat.altSlice.exists_edge_identity`: the edge from the identity to an arrow in a slice.
* `SSet.leftFibrations.exists_maps_isStronglyInitial_pullback_of_arrows`: the transport.
* `SSet.leftFibrations.exists_isStronglyInitial_pullback_of_arrows`: its first leg.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.altSlice

variable {D : SSet.{u}} {d a : D _⦋0⦌}

/-- In the slice under a vertex an arrow receives an edge from the identity, over itself. -/
theorem exists_edge_identity (ε : Edge d a) :
    ∃ η : Edge (coconeVertexOf (p := (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) (SSet.const d) d
      (SSet.comp_const _ _) (SSet.comp_const _ _)) (edgeVertex d ε),
      (forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app _ η.edge = ε.edge := by
  let G : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D :=
    (snd _ _ ▷ Δ[1]) ≫ minOne ≫ SSet.yonedaEquiv.symm ε.edge
  have hG₀ : ι₀ ≫ G = fst _ _ ≫ SSet.const d := by
    refine Eq.trans (b := snd _ _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
      SSet.yonedaEquiv.symm ε.edge) ?_ ?_
    · ext n ⟨z, s⟩
      refine congrArg ((SSet.yonedaEquiv.symm ε.edge).app n) ?_
      exact SSet.stdSimplex.ext _ _ fun (i : Fin _) => min_eq_right (Fin.zero_le _)
    · rw [SSet.comp_const]
      rw [SSet.const_comp, SSet.comp_const]
      refine congrArg SSet.const ?_
      exact (δ_one_yonedaEquiv (SSet.yonedaEquiv.symm ε.edge)).symm.trans
        ((congrArg (D.δ 1) (Equiv.apply_symm_apply _ _)).trans ε.src_eq)
  have hG₁ : ι₁ ≫ G = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge := by
    ext n ⟨z, s⟩
    refine congrArg ((SSet.yonedaEquiv.symm ε.edge).app n) ?_
    exact SSet.stdSimplex.ext _ _ fun (i : Fin _) => min_eq_left (Fin.le_last _)
  let e := SSet.yonedaEquiv (altSlice.lift G (SSet.yonedaEquiv.symm ε.edge) hG₀ hG₁)
  have he : (forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app _ e = ε.edge := by
    rw [← SSet.yonedaEquiv_comp, altSlice.lift_forget', Equiv.apply_symm_apply]
  refine ⟨Edge.mk e ?_ ?_, he⟩
  · refine (δ_one_yonedaEquiv _).trans (altSlice.obj_ext ?_ ?_)
    · ext n ⟨⟨z, o⟩, t⟩
      refine Eq.trans (congrArg ((SSet.yonedaEquiv.symm ε.edge).app n) ?_)
        (congrArg (fun φ => φ.app n t) (?_ : SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
          SSet.yonedaEquiv.symm ε.edge = SSet.const d))
      · exact SSet.stdSimplex.ext _ _ fun (i : Fin _) => min_eq_left (Fin.zero_le _)
      · rw [SSet.const_comp]
        exact congrArg SSet.const ((δ_one_yonedaEquiv (SSet.yonedaEquiv.symm ε.edge)).symm.trans
          ((congrArg (D.δ 1) (Equiv.apply_symm_apply _ _)).trans ε.src_eq))
    · apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (SSet.yonedaEquiv_const d).symm
      exact (congrArg ((forget _).app _) (δ_one_yonedaEquiv _).symm).trans
        ((δ_naturality_apply (forget _) 1 e).trans ((congrArg (D.δ 1) he).trans ε.src_eq))
  · refine (δ_zero_yonedaEquiv _).trans (altSlice.obj_ext ?_ ?_)
    · ext n ⟨⟨z, o⟩, t⟩
      exact congrArg ((SSet.yonedaEquiv.symm ε.edge).app n)
        (SSet.stdSimplex.ext _ _ fun (i : Fin _) => min_eq_right (Fin.le_last _))
    · apply SSet.yonedaEquiv.injective
      refine Eq.trans ?_ (SSet.yonedaEquiv_const a).symm
      exact (congrArg ((forget _).app _) (δ_zero_yonedaEquiv _).symm).trans
        ((δ_naturality_apply (forget _) 0 e).trans ((congrArg (D.δ 0) he).trans ε.tgt_eq))

end InfinityCat.altSlice

namespace SSet.leftFibrations

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- The ends of two lifts of an edge with the same source are joined by an invertible edge over
an identity. -/
theorem exists_invertible_of_lifts [Quasicategory S] (hp : leftFibrations p) {x y y' : X _⦋0⦌}
    (f : Edge x y) (g : Edge x y') (h : p.app _ f.edge = p.app _ g.edge) :
    ∃ e : Edge y y', Nonempty e.InvStruct ∧ p.app _ e.edge = S.σ 0 (p.app _ y) := by
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle f.edge g.edge (S.σ 1 (p.app _ f.edge))
    (f.src_eq.trans g.src_eq.symm) (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _) ((δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h)
  have h₀ : p.app _ (X.δ 0 τ) = S.σ 0 (p.app _ y) := by
    rw [δ_naturality_apply, hτ]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans ?_
    exact congrArg (S.σ 0) ((δ_naturality_apply p 0 f.edge).symm.trans
      (congrArg (p.app _) f.tgt_eq))
  let e : Edge y y' := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans f.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) hτ₁).trans g.tgt_eq))
  have hinv : X.IsInvertibleEdge e.edge := hp.isInvertibleEdge_of_map
    (h₀ ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  exact ⟨e, ((InfinityCat.isInvertibleEdge_iff_edge e).2 hinv).nonempty_invStruct, h₀⟩

/-- A corepresenting vertex moves along an invertible edge of the base. -/
theorem exists_isStronglyInitial_of_invertible [Quasicategory S] (hp : leftFibrations p)
    {x : X _⦋0⦌} (hx : InfinityCat.IsStronglyInitial x) {v₀ v : S _⦋0⦌} (hx₀ : p.app _ x = v₀)
    (e : Edge v₀ v) (he : Nonempty e.InvStruct) :
    ∃ (x' : X _⦋0⦌) (f : Edge x x'),
      InfinityCat.IsStronglyInitial x' ∧ p.app _ x' = v ∧ p.app _ f.edge = e.edge := by
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  subst hx₀
  obtain ⟨f, hf, hfe⟩ := exists_lift_edge hp x e.edge e.src_eq
  let f' : Edge x (X.δ 0 f) := Edge.mk f hf rfl
  have hinv : X.IsInvertibleEdge f'.edge := hp.isInvertibleEdge_of_map
    (hfe ▸ he.elim fun I => ⟨I.ofEq rfl⟩)
  obtain ⟨I⟩ := ((InfinityCat.isInvertibleEdge_iff_edge f').2 hinv).nonempty_invStruct
  exact ⟨_, f', hx.of_invStruct I,
    (δ_naturality_apply p 0 f).trans ((congrArg (S.δ 0) hfe).trans e.tgt_eq), hfe⟩

open InfinityCat in
/-- **Fibre products over a corepresented left fibration.**  If `X` is corepresented over `T d`,
the fibre product over it of left fibrations corepresented by ends of lifts of the images of
`εa : d ⟶ a` and `εb : d ⟶ b` is corepresented by the image, under maps over `T`, of the vertex
that corepresents the fibre product of the two arrows in the slice under `d`. -/
theorem exists_maps_isStronglyInitial_pullback_of_arrows [Quasicategory S] {D : SSet.{u}}
    [Quasicategory D] {T : D ⟶ S} (hT : InfinityCat.IsEquivalence T) (hp : leftFibrations p)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {d a b : D _⦋0⦌} (hxd : p.app _ x = T.app _ d)
    {Y P A B : SSet.{u}} {g : Y ⟶ X} {h : P ⟶ X}
    {ga : A ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    {gb : B ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    (hg : leftFibrations g) (hh : leftFibrations h) (hga : leftFibrations ga)
    (hgb : leftFibrations gb) {y : Y _⦋0⦌} {q : P _⦋0⦌} {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (hy : IsStronglyInitial y) (hq : IsStronglyInitial q) (ha₀ : IsStronglyInitial a₀)
    (hb₀ : IsStronglyInitial b₀) (εa : Edge d a) (εb : Edge d b)
    (hεa : ga.app _ a₀ = altSlice.edgeVertex d εa) (hεb : gb.app _ b₀ = altSlice.edgeVertex d εb)
    (α : Edge x (g.app _ y)) (hα : p.app _ α.edge = T.app _ εa.edge)
    (β : Edge x (h.app _ q)) (hβ : p.app _ β.edge = T.app _ εb.edge)
    {w : (pullback ga gb) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (z : (pullback g h) _⦋0⦌) (fa : A ⟶ Y) (fb : B ⟶ P), IsStronglyInitial z ∧
      fa ≫ g ≫ p = ga ≫ altSlice.forget _ ≫ T ∧ fb ≫ h ≫ p = gb ≫ altSlice.forget _ ≫ T ∧
      (pullback.fst g h).app _ z = fa.app _ ((pullback.fst ga gb).app _ w) ∧
      (pullback.snd g h).app _ z = fb.app _ ((pullback.snd ga gb).app _ w) ∧
      IsStronglyInitial (fa.app _ a₀) ∧
      (∃ e : Edge y (fa.app _ a₀), (g ≫ p).app _ e.edge = S.σ 0 ((g ≫ p).app _ y)) ∧
      ∃ e : Edge q (fb.app _ b₀), (h ≫ p).app _ e.edge = S.σ 0 ((h ≫ p).app _ q) := by
  let σ := altSlice.forget (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have := hσ.innerFibration
  have : Quasicategory (altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) :=
    quasicategory_of_innerFibration σ
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have hpT : InfinityCat.IsEquivalence (pullback.fst p T) :=
    ((isCoCartesianFibration hp).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback p T) hT hG.symm).1
  have hsnd : leftFibrations (pullback.snd p T) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p T) hp
  have hlift : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p = SSet.const d ≫ T := by
    rw [SSet.const_comp, SSet.const_comp, hxd]
  let l := SSet.yonedaEquiv (pullback.lift _ _ hlift)
  have hl₁ : (pullback.fst p T).app _ l = x := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
  have hl₂ : (pullback.snd p T).app _ l = d := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  have hl : IsStronglyInitial l := hpT.isStronglyInitial_of_app (hl₁.symm ▸ hx)
  have hd := HomInitial.isStronglyInitial_identity d
  obtain ⟨s, hs, hsl⟩ := exists_map_of_isStronglyInitial hsnd σ hd l
    (hl₂.trans (SSet.yonedaEquiv_const d).symm)
  have hseq : InfinityCat.IsEquivalence s :=
    isEquivalence_of_isStronglyInitial hσ hsnd s hs hd (hsl.symm ▸ hl)
  let t := s ≫ pullback.fst p T
  have ht : InfinityCat.IsEquivalence t := hseq.comp hpT
  have htp : t ≫ p = σ ≫ T := by
    rw [Category.assoc, pullback.condition, reassoc_of% hs]
  have htx : t.app _ _ = x := (congrArg ((pullback.fst p T).app _) hsl).trans hl₁
  obtain ⟨-, -, G', -, hG'⟩ := id ht
  -- the two left fibrations, pulled back to the slice
  have key : ∀ {R : SSet.{u}} {r : R ⟶ X}, leftFibrations r → ∀ {r₀ : R _⦋0⦌},
      IsStronglyInitial r₀ → ∀ {c : D _⦋0⦌} (ε : Edge d c) (γ : Edge x (r.app _ r₀)),
      p.app _ γ.edge = T.app _ ε.edge →
      ∃ r₁ : (pullback r t) _⦋0⦌, IsStronglyInitial r₁ ∧
        (pullback.snd r t).app _ r₁ = altSlice.edgeVertex d ε ∧
        ∃ f : Edge r₀ ((pullback.fst r t).app _ r₁),
          (r ≫ p).app _ f.edge = S.σ 0 ((r ≫ p).app _ r₀) := by
    intro R r hr r₀ hr₀ c ε γ hγ
    obtain ⟨η, hη⟩ := altSlice.exists_edge_identity ε
    let η' : Edge x (t.app _ (altSlice.edgeVertex d ε)) :=
      Edge.mk (t.app _ η.edge)
        ((δ_naturality_apply t 1 η.edge).symm.trans ((congrArg (t.app _) η.src_eq).trans htx))
        ((δ_naturality_apply t 0 η.edge).symm.trans (congrArg (t.app _) η.tgt_eq))
    have hη' : p.app _ γ.edge = p.app _ η'.edge :=
      hγ.trans ((congrArg (T.app _) hη).symm.trans
        (congrArg (fun φ : altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) ⟶ S =>
          φ.app _ η.edge) htp).symm)
    obtain ⟨e, he, hep⟩ := exists_invertible_of_lifts hp γ η' hη'
    obtain ⟨r', f, hr', hr'e, hfe⟩ := exists_isStronglyInitial_of_invertible hr hr₀ rfl e he
    have hc : (SSet.const r' : (Δ[0] : SSet.{u}) ⟶ R) ≫ r =
        SSet.const (altSlice.edgeVertex d ε) ≫ t := by
      rw [SSet.const_comp, SSet.const_comp, hr'e]
    have hl : (pullback.fst r t).app _ (SSet.yonedaEquiv (pullback.lift _ _ hc)) = r' := by
      rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
    refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hc), ?_, ?_,
      f.ofEq rfl hl.symm, (congrArg (p.app _) hfe).trans hep⟩
    · refine ((isCoCartesianFibration hr).exists_isEquivalence_lift_of_isPullback
        (IsPullback.of_hasPullback r t) ht hG'.symm).1.isStronglyInitial_of_app ?_
      rwa [hl]
    · rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]
  obtain ⟨y₁, hy₁, hy₁v, ey, hey⟩ := key hg hy εa α hα
  obtain ⟨q₁, hq₁, hq₁v, eq, heq⟩ := key hh hq εb β hβ
  have hg' : leftFibrations (pullback.snd g t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback g t) hg
  have hh' : leftFibrations (pullback.snd h t) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback h t) hh
  obtain ⟨f₁, f₂, hf₁, hf₂, hf₁a, hf₂b, hz'⟩ := exists_maps_isStronglyInitial_pullback hga hgb
    hg' hh' ha₀ hb₀ hy₁ hq₁ (hy₁v.trans hεa.symm) (hq₁v.trans hεb.symm) hw
  -- and back
  let π := pullback.fst g h ≫ g
  have hπ : leftFibrations π := fst_comp_pullback hg hh
  let ψ : pullback (pullback.snd g t) (pullback.snd h t) ⟶ pullback π t :=
    pullback.lift
      (pullback.lift (pullback.fst _ _ ≫ pullback.fst g t) (pullback.snd _ _ ≫ pullback.fst h t)
        (by rw [Category.assoc, Category.assoc, pullback.condition, pullback.condition,
          pullback.condition_assoc]))
      (pullback.fst _ _ ≫ pullback.snd g t)
      (by rw [pullback.lift_fst_assoc, Category.assoc, pullback.condition, Category.assoc])
  let χ : pullback π t ⟶ pullback (pullback.snd g t) (pullback.snd h t) :=
    pullback.lift
      (pullback.lift (pullback.fst π t ≫ pullback.fst g h) (pullback.snd π t)
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.lift (pullback.fst π t ≫ pullback.snd g h) (pullback.snd π t)
        (by rw [Category.assoc, ← pullback.condition (f := g)]; exact pullback.condition))
      (by rw [pullback.lift_snd, pullback.lift_snd])
  have : IsIso ψ := ⟨χ, by
      refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) <;>
        simp only [ψ, χ, Category.assoc, Category.id_comp, pullback.lift_fst,
          pullback.lift_fst_assoc, pullback.lift_snd]
      exact pullback.condition, by
      refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
        simp only [ψ, χ, Category.assoc, Category.id_comp, pullback.lift_fst,
          pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]⟩
  have hm : InfinityCat.IsEquivalence (pullback.fst π t) :=
    ((isCoCartesianFibration hπ).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback π t) ht hG'.symm).1
  refine ⟨_, f₁ ≫ pullback.fst g t, f₂ ≫ pullback.fst h t,
    hm.isStronglyInitial_app ((isStronglyInitial_app_iff_of_isIso ψ _).2 hz'), ?_, ?_, ?_, ?_,
    ((isCoCartesianFibration hg).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback g t) ht hG'.symm).1.isStronglyInitial_app
        ((congrArg IsStronglyInitial hf₁a).mpr hy₁),
    ⟨ey.ofEq rfl (congrArg ((pullback.fst g t).app _) hf₁a.symm), hey⟩,
    eq.ofEq rfl (congrArg ((pullback.fst h t).app _) hf₂b.symm), heq⟩
  · rw [Category.assoc, pullback.condition_assoc, htp, reassoc_of% hf₁]
  · rw [Category.assoc, pullback.condition_assoc, htp, reassoc_of% hf₂]
  · refine congrArg (fun φ : pullback ga gb ⟶ Y => φ.app _ w)
      (?_ : pullback.lift _ _ _ ≫ ψ ≫ pullback.fst π t ≫ pullback.fst g h =
        pullback.fst ga gb ≫ f₁ ≫ pullback.fst g t)
    simp only [ψ, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [Category.assoc]
  · refine congrArg (fun φ : pullback ga gb ⟶ P => φ.app _ w)
      (?_ : pullback.lift _ _ _ ≫ ψ ≫ pullback.fst π t ≫ pullback.snd g h =
        pullback.snd ga gb ≫ f₂ ≫ pullback.fst h t)
    simp only [ψ, pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [Category.assoc]

open InfinityCat in
/-- Fibre products over a corepresented left fibration, by the first leg: if `X` is corepresented
over `T d`,
the fibre product over it of left fibrations corepresented by ends of lifts of the images of
`εa : d ⟶ a` and `εb : d ⟶ b` is corepresented over `T` of the vertex that corepresents the
fibre product of the two arrows in the slice under `d`, and a map of the first slice to the
first factor over `T` carries the one to the other. -/
theorem exists_isStronglyInitial_pullback_of_arrows [Quasicategory S] {D : SSet.{u}}
    [Quasicategory D] {T : D ⟶ S} (hT : InfinityCat.IsEquivalence T) (hp : leftFibrations p)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {d a b : D _⦋0⦌} (hxd : p.app _ x = T.app _ d)
    {Y P A B : SSet.{u}} {g : Y ⟶ X} {h : P ⟶ X}
    {ga : A ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    {gb : B ⟶ altSlice (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    (hg : leftFibrations g) (hh : leftFibrations h) (hga : leftFibrations ga)
    (hgb : leftFibrations gb) {y : Y _⦋0⦌} {q : P _⦋0⦌} {a₀ : A _⦋0⦌} {b₀ : B _⦋0⦌}
    (hy : IsStronglyInitial y) (hq : IsStronglyInitial q) (ha₀ : IsStronglyInitial a₀)
    (hb₀ : IsStronglyInitial b₀) (εa : Edge d a) (εb : Edge d b)
    (hεa : ga.app _ a₀ = altSlice.edgeVertex d εa) (hεb : gb.app _ b₀ = altSlice.edgeVertex d εb)
    (α : Edge x (g.app _ y)) (hα : p.app _ α.edge = T.app _ εa.edge)
    (β : Edge x (h.app _ q)) (hβ : p.app _ β.edge = T.app _ εb.edge)
    {w : (pullback ga gb) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (z : (pullback g h) _⦋0⦌) (f : A ⟶ Y), IsStronglyInitial z ∧
      (pullback.fst g h ≫ g ≫ p).app _ z =
        T.app _ ((pullback.fst ga gb ≫ ga ≫ altSlice.forget _).app _ w) ∧
      f ≫ g ≫ p = ga ≫ altSlice.forget _ ≫ T ∧ IsStronglyInitial (f.app _ a₀) ∧
        (pullback.fst g h).app _ z = f.app _ ((pullback.fst ga gb).app _ w) := by
  obtain ⟨z, fa, fb, hz, hfa, -, hza, -, ha, -⟩ :=
    exists_maps_isStronglyInitial_pullback_of_arrows hT hp hx hxd hg hh hga hgb hy hq ha₀ hb₀ εa εb
      hεa hεb α hα β hβ hw
  refine ⟨z, fa, hz, ?_, hfa, ha, hza⟩
  refine (congrArg ((g ≫ p).app _) hza).trans ?_
  exact congrArg (fun φ : A ⟶ S => φ.app _ ((pullback.fst ga gb).app _ w)) hfa

end SSet.leftFibrations
