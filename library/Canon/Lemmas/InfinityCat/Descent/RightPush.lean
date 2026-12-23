import Canon.Lemmas.InfinityCat.Descent.RightPairing
import Canon.Lemmas.InfinityCat.VertexSubcomplex

/-!
# Pushing families of arrows along a transformation of parameters

Let `p : X ⟶ S` be a coCartesian fibration, `ev : A ⊗ I ⟶ X` a family of coCartesian sections
over `ι : I ⟶ S`, `d` one more, and `β : Δ[1] ⊗ I ⟶ I` a transformation of the identity.  An
arrow `ev(a, i) ⟶ d i` is then pushed along the edge `β i` to an arrow over its end: the square
on it whose two sides are the values of the sections at `β i` (compare Lurie, *Higher algebra*,
proof of Corollary 4.7.5.3).

## Main definitions and results

* `InfinityCat.IsPushSquare`: the squares that push families of arrows.
* `InfinityCat.exists_isPushSquare`: they exist, with values prescribed on a subobject.
* `InfinityCat.vertArrows.isFinalOver_of_reindex`: final arrows stay final under reindexing.
* `InfinityCat.IsFinalOver.exists_extension_of_mono`: extension of sections through final values.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed

namespace InfinityCat

variable {A I K J S X T T' T₀ Z B : SSet.{u}}

/-- The cylinder traced by the values at the transformation of a family of objects. -/
abbrev pushSource (ev : A ⊗ I ⟶ X) (β : Δ[1] ⊗ I ⟶ I) (a : T ⟶ A) (t : T ⟶ I) :
    Δ[1] ⊗ T ⟶ X :=
  lift (snd _ _ ≫ a) ((Δ[1] : SSet.{u}) ◁ t ≫ β) ≫ ev

/-- The cylinder traced by the values of a section at the transformation. -/
abbrev pushTarget (d : I ⟶ X) (β : Δ[1] ⊗ I ⟶ I) (t : T ⟶ I) : Δ[1] ⊗ T ⟶ X :=
  (Δ[1] : SSet.{u}) ◁ t ≫ β ≫ d

/-- The square `L` *pushes* the family of arrows `W` along `β`: it starts at `W`, its two other
sides are the values of the two sections at `β`, and it lies over `β`. -/
def IsPushSquare (p : X ⟶ S) (ι : I ⟶ S) (ev : A ⊗ I ⟶ X) (d : I ⟶ X) (β : Δ[1] ⊗ I ⟶ I)
    (a : T ⟶ A) (t : T ⟶ I) (W : Δ[1] ⊗ T ⟶ X) (L : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ X) : Prop :=
  endIncl 0 _ ≫ L = W ∧ (Δ[1] : SSet.{u}) ◁ endIncl 0 T ≫ L = pushSource ev β a t ∧
    (Δ[1] : SSet.{u}) ◁ endIncl 1 T ≫ L = pushTarget d β t ∧
      L ≫ p = (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ (Δ[1] : SSet.{u}) ◁ t ≫ β ≫ ι

variable {p : X ⟶ S} {ι : I ⟶ S} {ev : A ⊗ I ⟶ X} {d : I ⟶ X} {β : Δ[1] ⊗ I ⟶ I}

/-- The squares that push are natural in the parameters. -/
theorem IsPushSquare.comp {a : T ⟶ A} {t : T ⟶ I} {W : Δ[1] ⊗ T ⟶ X}
    {L : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ X} (h : IsPushSquare p ι ev d β a t W L) (f : T' ⟶ T) :
    IsPushSquare p ι ev d β (f ≫ a) (f ≫ t) ((Δ[1] : SSet.{u}) ◁ f ≫ W)
      ((Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ f) ≫ L) := by
  obtain ⟨h₀, hs, ht, hp⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← endIncl_naturality_assoc, h₀]
  · rw [← whiskerLeft_comp_assoc, ← endIncl_naturality, whiskerLeft_comp_assoc, hs, pushSource,
      pushSource, comp_lift_assoc, whiskerLeft_snd_assoc, whiskerLeft_comp_assoc]
  · rw [← whiskerLeft_comp_assoc, ← endIncl_naturality, whiskerLeft_comp_assoc, ht, pushTarget,
      pushTarget, whiskerLeft_comp_assoc]
  · rw [Category.assoc, hp, ← whiskerLeft_comp_assoc, whiskerLeft_snd, whiskerLeft_comp_assoc,
      whiskerLeft_comp_assoc]

/-- The edges of the cylinder of values at the transformation are coCartesian. -/
theorem isCoCartesianEdge_pushSource
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    (a : T ⟶ A) (t : T ⟶ I) (k : T _⦋0⦌) :
    IsCoCartesianEdge p (cylinderEdge (pushSource ev β a t) k) := by
  rw [pushSource, cylinderEdge_comp]
  have e : cylinderEdge (lift (snd _ _ ≫ a) ((Δ[1] : SSet.{u}) ◁ t ≫ β)) k =
      (A.σ 0 (a.app _ k), cylinderEdge ((Δ[1] : SSet.{u}) ◁ t ≫ β) k) :=
    Prod.ext (cylinderEdge_snd a k) rfl
  rw [e]
  exact hevc _ _

/-- **Arrows are pushed along a transformation**, with prescribed values on a subobject. -/
theorem exists_isPushSquare [InnerFibration p] (hp : IsCoCartesianFibration p)
    (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) (hβ : endIncl 0 I ≫ β = 𝟙 I)
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f))
    (a : T ⟶ A) (t : T ⟶ I) (W : Δ[1] ⊗ T ⟶ X) (hW₀ : endIncl 0 T ≫ W = lift a t ≫ ev)
    (hW₁ : endIncl 1 T ≫ W = t ≫ d) (hWp : W ≫ p = snd _ _ ≫ t ≫ ι)
    (i : T₀ ⟶ T) [Mono i] (c : Δ[1] ⊗ (Δ[1] ⊗ T₀) ⟶ X)
    (hc : IsPushSquare p ι ev d β (i ≫ a) (i ≫ t) ((Δ[1] : SSet.{u}) ◁ i ≫ W) c) :
    ∃ L, IsPushSquare p ι ev d β a t W L ∧
      (Δ[1] : SSet.{u}) ◁ ((Δ[1] : SSet.{u}) ◁ i) ≫ L = c := by
  obtain ⟨hc₀, hcs, hct, hcp⟩ := hc
  let e : Fin 2 → (Δ[1] ⊗ T ⟶ X) := ![pushSource ev β a t, pushTarget d β t]
  let b : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ S :=
    (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ (Δ[1] : SSet.{u}) ◁ t ≫ β ≫ ι
  obtain ⟨g, hge, hgc, hgp⟩ := exists_square_desc i e c p b
    (fun ε => by
      match ε with
      | 0 =>
        change _ = _ ≫ pushSource ev β a t
        rw [hcs, pushSource, pushSource, comp_lift_assoc, whiskerLeft_snd_assoc,
          whiskerLeft_comp_assoc]
      | 1 =>
        change _ = _ ≫ pushTarget d β t
        rw [hct, pushTarget, pushTarget, whiskerLeft_comp_assoc])
    (fun ε => by
      change _ = _ ≫ (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ _
      rw [← whiskerLeft_comp_assoc, lift_snd, whiskerLeft_id, Category.id_comp]
      match ε with
      | 0 =>
        change pushSource ev β a t ≫ p = _
        rw [Category.assoc, hev, lift_snd_assoc, Category.assoc]
      | 1 =>
        change pushTarget d β t ≫ p = _
        rw [Category.assoc, Category.assoc, hd])
    (by
      rw [hcp]
      change _ = _ ≫ (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ _
      rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, whiskerLeft_snd,
        whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc])
  have hβt : endIncl 0 T ≫ (Δ[1] : SSet.{u}) ◁ t ≫ β = t := by
    rw [← endIncl_naturality_assoc, hβ, Category.comp_id]
  obtain ⟨L, hLp, hLg, hLW, -⟩ := hp.hasForwardTransport (endsUnion i).ι W b g
    (by
      change _ ≫ (Δ[1] : SSet.{u}) ◁ snd _ _ ≫ _ = _
      rw [← endIncl_naturality_assoc, reassoc_of% hβt, hWp])
    hgp
    (endsUnion.hom_ext i (fun ε => by
      rw [endIncl_naturality_assoc, hge, ← Category.assoc _ (endsUnion i).ι, endsUnion.ofEnd_ι]
      match ε with
      | 0 =>
        change endIncl 0 T ≫ pushSource ev β a t = _
        rw [pushSource, comp_lift_assoc, hβt, lift_snd_assoc, Category.id_comp, hW₀]
      | 1 =>
        change endIncl 0 T ≫ pushTarget d β t = _
        rw [pushTarget, reassoc_of% hβt, hW₁])
      (by
      rw [endIncl_naturality_assoc, hgc, ← Category.assoc _ (endsUnion i).ι,
        endsUnion.ofCylinder_ι, hc₀]))
    (fun k => by
      obtain ⟨ε, x, hx⟩ := exists_endIncl_app_eq k.1
      obtain rfl : k = (endsUnion.ofEnd i ε).app _ x := Subtype.ext hx.symm
      rw [← cylinderEdge_whiskerLeft, hge]
      match ε with
      | 0 => exact isCoCartesianEdge_pushSource hevc a t x
      | 1 =>
        change IsCoCartesianEdge p (cylinderEdge (pushTarget d β t) x)
        rw [pushTarget, ← Category.assoc, cylinderEdge_comp]
        exact hdc _)
  have hLe : ∀ ε, (Δ[1] : SSet.{u}) ◁ endIncl ε T ≫ L = e ε := fun ε => by
    rw [← endsUnion.ofEnd_ι i ε, whiskerLeft_comp_assoc, hLg, hge]
  refine ⟨L, ⟨hLW, hLe 0, hLe 1, hLp⟩, ?_⟩
  rw [← endsUnion.ofCylinder_ι i, whiskerLeft_comp_assoc, hLg, hgc]

/-- Arrows are pushed along a transformation. -/
theorem exists_isPushSquare' [InnerFibration p] (hp : IsCoCartesianFibration p)
    (hev : ev ≫ p = snd A I ≫ ι) (hd : d ≫ p = ι) (hβ : endIncl 0 I ≫ β = 𝟙 I)
    (hevc : ∀ (a : A _⦋0⦌) (f : I _⦋1⦌), IsCoCartesianEdge p (ev.app _ (A.σ 0 a, f)))
    (hdc : ∀ f : I _⦋1⦌, IsCoCartesianEdge p (d.app _ f))
    (a : T ⟶ A) (t : T ⟶ I) (W : Δ[1] ⊗ T ⟶ X) (hW₀ : endIncl 0 T ≫ W = lift a t ≫ ev)
    (hW₁ : endIncl 1 T ≫ W = t ≫ d) (hWp : W ≫ p = snd _ _ ≫ t ≫ ι) :
    ∃ L, IsPushSquare p ι ev d β a t W L := by
  let T₀ : T.Subcomplex := ⊥
  let c : Δ[1] ⊗ (Δ[1] ⊗ (T₀ : SSet.{u})) ⟶ X :=
    { app := fun _ => ↾fun x => (x.2.2.2 : False).elim
      naturality := fun _ _ _ => by ext x; exact (x.2.2.2 : False).elim }
  obtain ⟨L, hL, -⟩ := exists_isPushSquare hp hev hd hβ hevc hdc a t W hW₀ hW₁ hWp T₀.ι c
    ⟨by ext _ x; exact (x.2.2 : False).elim, by ext _ x; exact (x.2.2 : False).elim,
      by ext _ x; exact (x.2.2 : False).elim, by ext _ x; exact (x.2.2.2 : False).elim⟩
  exact ⟨L, hL⟩

/-- The pushed arrows, as a family of arrows over the new parameters. -/
theorem IsPushSquare.exists_pushed {A' : SSet.{u}} {res : A ⟶ A'} {ev' : A' ⊗ K ⟶ X}
    {add : I ⟶ K} {γ : K ⟶ I} (hev : ev ≫ p = snd A I ≫ ι)
    (hres : res ▷ K ≫ ev' = A ◁ γ ≫ ev) (hβ : endIncl 1 I ≫ β = add ≫ γ)
    {a : T ⟶ A} {t : T ⟶ I} {W : Δ[1] ⊗ T ⟶ X} {L : Δ[1] ⊗ (Δ[1] ⊗ T) ⟶ X}
    (h : IsPushSquare p ι ev d β a t W L) :
    ∃ m : T ⟶ vertArrows p ev' (γ ≫ d),
      m ≫ vertArrows.π₀ p ev' (γ ≫ d) = lift (a ≫ res) (t ≫ add) ∧
        m ≫ vertArrows.π₁ p ev' (γ ≫ d) = t ≫ add ∧ vertArrows.arrow m = endIncl 1 _ ≫ L := by
  obtain ⟨-, hs, ht, hp⟩ := h
  have hβt : endIncl 1 T ≫ (Δ[1] : SSet.{u}) ◁ t ≫ β = t ≫ add ≫ γ := by
    rw [← endIncl_naturality_assoc, hβ]
  have hsrc : lift (a ≫ res) (t ≫ add) ≫ ev' = lift a (t ≫ add ≫ γ) ≫ ev := by
    have e : lift (a ≫ res) (t ≫ add) = lift a (t ≫ add) ≫ res ▷ K := by
      rw [lift_whiskerRight]
    rw [e, Category.assoc, hres, lift_whiskerLeft_assoc, Category.assoc]
  refine vertArrows.exists_lift _ _ _ ?_ ?_ ?_
  · rw [endIncl_naturality_assoc, hs, hsrc, pushSource, comp_lift_assoc, hβt,
      lift_snd_assoc, Category.id_comp]
  · rw [endIncl_naturality_assoc, ht, pushTarget, reassoc_of% hβt, Category.assoc]
  · rw [Category.assoc, hp, reassoc_of% hsrc, hev, lift_snd_assoc, Category.assoc,
      Category.assoc, ← endIncl_naturality_assoc, reassoc_of% hβt]

namespace vertArrows

/-- A vertex whose image after reindexing is final over the parameters is final over them. -/
theorem isFinalOver_of_reindex [InnerFibration p] {ev : A ⊗ K ⟶ X} {dK : K ⟶ X} {ιK : K ⟶ S}
    [Mono ιK] (hev : ev ≫ p = snd A K ≫ ιK) (hd : dK ≫ p = ιK) (c : J ⟶ K) [Mono c]
    (m : vertArrows p (A ◁ c ≫ ev) (c ≫ dK) ⟶ vertArrows p ev dK)
    (hm₀ : m ≫ π₀ p ev dK = π₀ p (A ◁ c ≫ ev) (c ≫ dK) ≫ A ◁ c)
    (hm₁ : m ≫ π₁ p ev dK = π₁ p (A ◁ c ≫ ev) (c ≫ dK) ≫ c)
    (hma : arrow m = arrow (𝟙 (vertArrows p (A ◁ c ≫ ev) (c ≫ dK))))
    {z : (vertArrows p (A ◁ c ≫ ev) (c ≫ dK)) _⦋0⦌}
    (hz : IsFinalOver (π₁ p ev dK) (m.app _ z)) :
    IsFinalOver (π₁ p (A ◁ c ≫ ev) (c ≫ dK)) z := by
  intro n σ τ hστ hσz
  have : Mono (A ◁ c) := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun _ _ h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (c.app d)).1 inferInstance (congrArg Prod.snd h :))
  obtain ⟨l', hl'σ, hl'τ⟩ := hz n (σ ≫ m) (τ ≫ c)
    (by rw [Category.assoc, hm₁, reassoc_of% hστ])
    (by rw [NatTrans.comp_app_apply, hσz])
  have hl₀ : l' ≫ π₀ p ev dK = lift (l' ≫ π₀ p ev dK ≫ fst A K) τ ≫ A ◁ c := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        π₀_comp_snd hev hd, hl'τ]
  obtain ⟨l, hl₀', hl₁, hla⟩ := exists_lift (q := p) (f₀ := A ◁ c ≫ ev) (f₁ := c ≫ dK)
    (lift (l' ≫ π₀ p ev dK ≫ fst A K) τ) τ (arrow l')
    (by rw [endIncl_zero_arrow, reassoc_of% hl₀])
    (by rw [endIncl_one_arrow, reassoc_of% hl'τ])
    (by rw [arrow_comp_proj, reassoc_of% hl₀, Category.assoc])
  refine ⟨l, hom_ext ?_ ?_ ?_, hl₁⟩
  · rw [Category.assoc, hl₀', ← cancel_mono (A ◁ c), Category.assoc, ← hl₀, reassoc_of% hl'σ,
      hm₀, Category.assoc]
  · rw [Category.assoc, hl₁, hστ]
  · rw [arrow_comp, hla, ← arrow_comp, hl'σ, arrow_comp, hma, ← arrow_comp, Category.comp_id]

/-- The reindexing of families of vertical arrows. -/
theorem exists_reindex (ev : A ⊗ K ⟶ X) (dK : K ⟶ X) (c : J ⟶ K) :
    ∃ m : vertArrows p (A ◁ c ≫ ev) (c ≫ dK) ⟶ vertArrows p ev dK,
      m ≫ π₀ p ev dK = π₀ p (A ◁ c ≫ ev) (c ≫ dK) ≫ A ◁ c ∧
        m ≫ π₁ p ev dK = π₁ p (A ◁ c ≫ ev) (c ≫ dK) ≫ c ∧
          arrow m = arrow (𝟙 (vertArrows p (A ◁ c ≫ ev) (c ≫ dK))) := by
  refine exists_lift _ _ _ ?_ ?_ ?_
  · rw [endIncl_zero_arrow, Category.id_comp, Category.assoc]
  · rw [endIncl_one_arrow, Category.id_comp, Category.assoc]
  · rw [arrow_comp_proj, Category.id_comp]
    simp only [Category.assoc]

end vertArrows

/-- A map given on a simplicial subobject and at the other vertices extends over the base when
all the values at vertices are final over it. -/
theorem IsFinalOver.exists_extension_of_mono {π : Z ⟶ S} (j : T ⟶ B) [Mono j] (f : T ⟶ Z)
    (v : B ⟶ S) (hfv : f ≫ π = j ≫ v) (hf : ∀ k, IsFinalOver π (f.app _ k))
    (hB : ∀ b : B _⦋0⦌, (∃ k, j.app _ k = b) ∨ ∃ z, π.app _ z = v.app _ b ∧ IsFinalOver π z) :
    ∃ F : B ⟶ Z, j ≫ F = f ∧ F ≫ π = v := by
  classical
  have hval : ∀ b : B _⦋0⦌, ∃ z, π.app _ z = v.app _ b ∧ IsFinalOver π z ∧
      ∀ k, j.app _ k = b → z = f.app _ k := by
    intro b
    by_cases h : ∃ k, j.app _ k = b
    · obtain ⟨k, rfl⟩ := h
      refine ⟨f.app _ k, (congrArg (fun φ => φ.app _ k) hfv :), hf k, fun k' hk' => ?_⟩
      rw [(mono_iff_injective (j.app (op ⦋0⦌))).1 inferInstance hk']
    · obtain ⟨z, hz, hzf⟩ := (hB b).resolve_left h
      exact ⟨z, hz, hzf, fun k hk => absurd ⟨k, hk⟩ h⟩
  choose m hmv hmf hmj using hval
  obtain ⟨F₀, hF₀, hF₀v⟩ := IsFinalOver.exists_extension_vertices m v hmv fun _ _ _ => hmf _
  have : IsIso (Subcomplex.toRange j) := inferInstance
  obtain ⟨f', hfR, hfV⟩ := exists_glue (Subcomplex.range j) (vertexSubcomplex B)
    (Subcomplex.range j ⊔ vertexSubcomplex B) le_rfl (inv (Subcomplex.toRange j) ≫ f)
    ((vertexSubcomplex B).ι ≫ F₀) (by
      rintro d x ⟨y, rfl⟩ hx'
      obtain ⟨b, hb'⟩ := exists_eq_map_const ⟨j.app d y, hx'⟩
      have hb : B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b = j.app d y :=
        (congrArg Subtype.val hb').symm
      have e : (inv (Subcomplex.toRange j)).app d ⟨j.app d y, y, rfl⟩ = y :=
        congrArg (fun φ : T ⟶ T => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange j))
      change f.app d ((inv (Subcomplex.toRange j)).app d ⟨j.app d y, _⟩) = F₀.app d (j.app d y)
      rw [e]
      obtain ⟨y₀, rfl⟩ : ∃ y₀, T.map (SimplexCategory.const d.unop ⦋0⦌ 0).op y₀ = y := by
        have hret : B.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
            (B.map (SimplexCategory.const d.unop ⦋0⦌ 0).op b) = b := by
          rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim
            (SimplexCategory.const ⦋0⦌ d.unop 0 ≫ SimplexCategory.const d.unop ⦋0⦌ 0) (𝟙 _),
            op_id, Functor.map_id_apply]
        refine ⟨T.map (SimplexCategory.const ⦋0⦌ d.unop 0).op y,
          (mono_iff_injective (j.app d)).1 inferInstance ?_⟩
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, ← hb, hret]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply, hF₀,
        ← hmj _ _ rfl])
  have hA : ∀ b : B _⦋0⦌, b ∈ (Subcomplex.range j ⊔ vertexSubcomplex B).obj (op ⦋0⦌) :=
    fun b => Or.inr (mem_vertexSubcomplex b)
  obtain ⟨F, hF, hFv⟩ := IsFinalOver.exists_extension (π := π) _ hA f' v (by
      ext d ⟨x, hx⟩
      change π.app d (f'.app d ⟨x, hx⟩) = v.app d x
      rcases id hx with hx' | hx'
      · obtain ⟨y, rfl⟩ := hx'
        rw [hfR d _ hx ⟨y, rfl⟩]
        have e : (inv (Subcomplex.toRange j)).app d ⟨j.app d y, y, rfl⟩ = y :=
          congrArg (fun φ : T ⟶ T => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange j))
        change π.app d (f.app d ((inv (Subcomplex.toRange j)).app d ⟨j.app d y, _⟩)) = _
        rw [e]
        exact congrArg (fun φ : T ⟶ S => φ.app d y) hfv
      · rw [hfV d x hx hx']
        exact congrArg (fun φ : B ⟶ S => φ.app d x) hF₀v)
    fun n b _ _ => by
      rw [hfV _ _ _ (mem_vertexSubcomplex _)]
      exact (hF₀ _).symm ▸ hmf _
  refine ⟨F, ?_, hFv⟩
  ext d y
  have h := congrArg (fun φ => φ.app d ⟨j.app d y, Or.inl ⟨y, rfl⟩⟩) hF
  refine h.trans ((hfR d _ _ ⟨y, rfl⟩).trans ?_)
  exact congrArg (f.app d)
    (congrArg (fun φ : T ⟶ T => φ.app d y) (IsIso.hom_inv_id (Subcomplex.toRange j)))

end InfinityCat
