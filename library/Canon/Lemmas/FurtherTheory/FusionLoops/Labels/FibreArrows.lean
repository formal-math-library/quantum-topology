import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.FibrewiseEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.HoPullbackFibration

/-!
# Arrows of a fibre over a constant simplicial space

* `exists_hoArrow_fibre`: an arrow between points of the fibre whose image is the identity of `e`
  comes from the fibre.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen MonoidalClosed _root_.HigherCat HigherCat

namespace FusionFieldTheory.Converse

section Pullback

variable {F E M : SSet.{u}} {i : F ⟶ E} {q : E ⟶ M} {b : M _⦋0⦌}

/-- The two ends of a map of the interval lie in one path component. -/
theorem π₀_mk_interval (ρ : Δ[1] ⟶ E) :
    SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex 0 ≫ ρ)) =
      SSet.π₀.mk (SSet.yonedaEquiv (intervalVertex 1 ≫ ρ)) :=
  SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv ρ)
    (by rw [intervalVertex, ← SSet.stdSimplex.δ_one_eq_const, ← SSet.stdSimplex.yonedaEquiv_δ_comp])
    (by rw [intervalVertex, ← SSet.stdSimplex.δ_zero_eq_const,
      ← SSet.stdSimplex.yonedaEquiv_δ_comp]))

/-- A point of the total space of a Kan fibration in the path component over that of `b` is in
the path component of a point of the fibre over `b`. -/
theorem exists_π₀_mk_of_fibre [SSet.KanComplex M] [Fibration q]
    (hp : IsPullback i (SSet.stdSimplex.isTerminalObj₀.from F) q (SSet.const b))
    (v : E _⦋0⦌) (h : SSet.π₀.mk (q.app _ v) = SSet.π₀.mk b) :
    ∃ a : F _⦋0⦌, SSet.π₀.mk (i.app _ a) = SSet.π₀.mk v := by
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq M h
  obtain ⟨G, hG, hG₀⟩ := exists_lift_homotopy q 0 (SSet.const v : Δ[0] ⟶ E)
    (snd _ _ ≫ SSet.yonedaEquiv.symm γ.edge)
    (by rw [SSet.const_comp, lift_snd_assoc, intervalVertex_zero_comp_edge])
  let ρ : Δ[1] ⟶ E := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ G
  have hv : ∀ j, intervalVertex j ≫ ρ =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ G := fun j => by
    rw [← Category.assoc]
    congr 1
    ext : 1
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd]
  have hw : (intervalVertex 1 ≫ ρ) ≫ q = 𝟙 _ ≫ SSet.const b := by
    rw [hv, Category.assoc, hG, lift_snd_assoc, intervalVertex_one_comp_edge, Category.id_comp]
  refine ⟨SSet.yonedaEquiv (hp.lift (intervalVertex 1 ≫ ρ) (𝟙 _) hw), ?_⟩
  rw [← SSet.yonedaEquiv_comp, hp.lift_fst, ← π₀_mk_interval, hv, hG₀, SSet.yonedaEquiv_const]

end Pullback

section MapSpace

variable {X Z Z' : SimplicialObject SSet.{u}} {K : SSet.{u}} {e : K _⦋0⦌}

/-- The map of spaces of arrows induced by a map of simplicial spaces, with the images of the two
end points given by equations. -/
noncomputable def mapSpaceMapOfEq (φ : Z ⟶ Z') {x y : (Z _⦋0⦌) _⦋0⦌} {x' y' : (Z' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y') :
    mapSpace Z x y ⟶ mapSpace Z' x' y' :=
  hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 Δ[0]) (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))
    (by ext : 1 <;> simp) (by subst hx hy; ext : 1 <;> simp [SSet.const_comp])

/-- An arrow is sent to the arrow with the class of its image. -/
theorem hoArrow_map_eq (φ : Z ⟶ Z') {x y : (Z _⦋0⦌) _⦋0⦌} {x' y' : (Z' _⦋0⦌) _⦋0⦌}
    (hx : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) x = x') (hy : (φ.app (op ⦋0⦌)).app (op ⦋0⦌) y = y')
    (c : SSet.π₀ (mapSpace Z x y)) :
    HoArrow.map φ ⟨x, y, c⟩ = ⟨x', y', SSet.mapπ₀ (mapSpaceMapOfEq φ hx hy) c⟩ := by
  subst hx hy
  rfl

variable {ι : X ⟶ Z} {π : Z ⟶ (Functor.const SimplexCategoryᵒᵖ).obj K}

/-- The image of a point of the fibre is `e`. -/
theorem app_fibre_eq
    (hp : ∀ m, IsPullback (ι.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π.app m)
      (SSet.const e)) (x : (X _⦋0⦌) _⦋0⦌) :
    (π.app (op ⦋0⦌)).app (op ⦋0⦌) ((ι.app (op ⦋0⦌)).app (op ⦋0⦌) x) = e := by
  have h := congrArg (fun f : X _⦋0⦌ ⟶ K => f.app (op ⦋0⦌) x)
    ((hp (op ⦋0⦌)).w.trans (SSet.comp_const _ _))
  exact h.trans (const_app_vertex e x)

variable {A C A' C' A'' C'' : SSet.{u}} {f : A ⟶ C} {g : Δ[0] ⟶ C} {f' : A' ⟶ C'}
  {g' : Δ[0] ⟶ C'} {f'' : A'' ⟶ C''} {g'' : Δ[0] ⟶ C''}

/-- Homotopy fibres commute with fibres over a vertex. -/
theorem isPullback_hoPullback_map_fibre {α : A ⟶ A'} {γ : C ⟶ C'} {α' : A' ⟶ A''}
    {γ' : C' ⟶ C''} (a : A'' _⦋0⦌) (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = 𝟙 _ ≫ g')
    (hf' : f' ≫ γ' = α' ≫ f'') (hg' : g' ≫ γ' = 𝟙 _ ≫ g'')
    (hα : IsPullback α (SSet.stdSimplex.isTerminalObj₀.from _) α' (SSet.const a))
    (hγ : IsPullback γ (SSet.stdSimplex.isTerminalObj₀.from _) γ' (SSet.const a ≫ f''))
    (w : SSet.const a ≫ f'' = 𝟙 _ ≫ g'') :
    IsPullback (hoPullback.map (f := f) (g := g) (f' := f') (g' := g') α (𝟙 _) γ hf hg)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      (hoPullback.map (f := f') (g := g') (f' := f'') (g' := g'') α' (𝟙 _) γ' hf' hg')
      (hoPullback.lift w) := by
  have hmα : Mono α :=
    ⟨fun _ _ h => hα.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have hmγ : Mono γ :=
    ⟨fun _ _ h => hγ.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have huniq : ∀ {T : SSet.{u}} (φ ψ : T ⟶ hoPullback f g),
      φ ≫ hoPullback.map α (𝟙 _) γ hf hg = ψ ≫ hoPullback.map α (𝟙 _) γ hf hg → φ = ψ := by
    intro T φ ψ h
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · rw [← cancel_mono α]
      simpa using congrArg (· ≫ hoPullback.fst f' g') h
    · have h' := congrArg (fun k => uncurry (k ≫ hoPullback.path f' g')) h
      simp only [Category.assoc, hoPullback.map_path] at h'
      rw [← Category.assoc, ← Category.assoc, uncurry_natural_right, uncurry_natural_right,
        cancel_mono] at h'
      exact uncurry_injective h'
  have hlift : ∀ {T : SSet.{u}} (v : T ⟶ hoPullback f' g')
      (_ : v ≫ hoPullback.map α' (𝟙 _) γ' hf' hg' =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ hoPullback.lift w),
      ∃ l, l ≫ hoPullback.map α (𝟙 _) γ hf hg = v := by
    intro T v hv
    have h₁ : (v ≫ hoPullback.fst _ _) ≫ α' =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const a := by
      simpa using congrArg (· ≫ hoPullback.fst f'' g'') hv
    have h₂ : uncurry (v ≫ hoPullback.path _ _) ≫ γ' =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const a ≫ f'' := by
      have h' := congrArg (fun k => uncurry (k ≫ hoPullback.path f'' g'')) hv
      simp only [Category.assoc, hoPullback.map_path, hoPullback.lift_path] at h'
      rw [← Category.assoc, uncurry_natural_right] at h'
      rw [h', ← Category.assoc (SSet.const a), ← Category.assoc _ _ (pathSpace.const C''),
        uncurry_natural_left, pathSpace.const, uncurry_curry, whiskerLeft_snd,
        ← Category.assoc]
      congr 1
    let l₂ := hγ.lift _ _ h₂
    have hl₂ : curry l₂ ≫ (ihom Δ[1]).map γ = v ≫ hoPullback.path f' g' := by
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, hγ.lift_fst]
    refine ⟨hoPullback.mk (hα.lift _ _ h₁) (SSet.stdSimplex.isTerminalObj₀.from _)
      (curry l₂) ?_ ?_, ?_⟩
    · rw [← cancel_mono γ, Category.assoc, hf, ← Category.assoc, hα.lift_fst, Category.assoc,
        Category.assoc, ← pathSpace.map_ev, reassoc_of% hl₂, hoPullback.condition₀]
    · rw [← cancel_mono γ, Category.assoc, hg, Category.id_comp, Category.assoc,
        ← pathSpace.map_ev, reassoc_of% hl₂, ← hoPullback.condition₁, ← Category.assoc]
      congr 1
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    · refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      · simp
      · simp [hl₂]
  have hcomm : hoPullback.map α (𝟙 _) γ hf hg ≫ hoPullback.map α' (𝟙 _) γ' hf' hg' =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ hoPullback.lift w := by
    refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · simp only [Category.assoc, hoPullback.map_fst, hoPullback.lift_fst,
        hoPullback.map_fst_assoc, hα.w]
      rw [← Category.assoc]
      congr 1
    · simp only [Category.assoc, hoPullback.map_path, hoPullback.lift_path,
        hoPullback.map_path_assoc, ← Functor.map_comp]
      apply uncurry_injective
      rw [uncurry_natural_right, hγ.w, ← Category.assoc (SSet.const a),
        ← Category.assoc _ _ (pathSpace.const C''), uncurry_natural_left, pathSpace.const,
        uncurry_curry, whiskerLeft_snd]
      simp only [← Category.assoc]
      congr 2
  exact IsPullback.mk ⟨hcomm⟩ ⟨PullbackCone.IsLimit.mk _
    (fun s => (hlift s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose)
    (fun s => (hlift s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose_spec)
    (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m h _ => huniq _ _ (h.trans (hlift s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose_spec.symm))⟩

/-- Pairs of points of the fibre are the fibre of pairs over the pair of the vertex. -/
theorem isPullback_tensorHom_fibre {γ : C ⟶ C'} {γ' : C' ⟶ C''} {c : C'' _⦋0⦌}
    (h : IsPullback γ (SSet.stdSimplex.isTerminalObj₀.from _) γ' (SSet.const c)) :
    IsPullback (γ ⊗ₘ γ) (SSet.stdSimplex.isTerminalObj₀.from _) (γ' ⊗ₘ γ')
      (SSet.const c ≫ lift (𝟙 _) (𝟙 _)) := by
  have hm : Mono γ :=
    ⟨fun _ _ e => h.hom_ext e (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  have side : ∀ {T : SSet.{u}} (r : T ⟶ C' ⊗ C') (_ : r ≫ (γ' ⊗ₘ γ') =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.const c ≫ lift (𝟙 _) (𝟙 _)),
      ∃ l, l ≫ (γ ⊗ₘ γ) = r := fun r hr => by
    refine ⟨lift (h.lift (r ≫ fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _) ?_)
      (h.lift (r ≫ snd _ _) (SSet.stdSimplex.isTerminalObj₀.from _) ?_), ?_⟩
    · have := congrArg (· ≫ fst _ _) hr
      simpa using this
    · have := congrArg (· ≫ snd _ _) hr
      simpa using this
    · ext : 1 <;> simp
  have key : ∀ {T : SSet.{u}} {m m' : T ⟶ C ⊗ C}, m ≫ (γ ⊗ₘ γ) = m' ≫ (γ ⊗ₘ γ) → m = m' :=
    fun e => by
      ext1
      · rw [← cancel_mono γ]
        simpa using congrArg (· ≫ fst _ _) e
      · rw [← cancel_mono γ]
        simpa using congrArg (· ≫ snd _ _) e
  refine IsPullback.mk ⟨?_⟩ ⟨PullbackCone.IsLimit.mk _
    (fun s => (side s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose)
    (fun s => (side s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose_spec)
    (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun s m h₁ _ => key (h₁.trans (side s.fst (s.condition.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext s.snd _)))).choose_spec.symm))⟩
  ext1
  · rw [Category.assoc, Category.assoc, Category.assoc, tensorHom_fst, tensorHom_fst_assoc,
      h.w, lift_fst, Category.comp_id, ← Category.assoc]
    congr 1
  · rw [Category.assoc, Category.assoc, Category.assoc, tensorHom_snd, tensorHom_snd_assoc,
      h.w, lift_snd, Category.comp_id, ← Category.assoc]
    congr 1

/-- The map of the point given by an arrow with constant paths. -/
theorem const_point (Y : SimplicialObject SSet.{u}) {x y : (Y _⦋0⦌) _⦋0⦌} (a : (Y _⦋1⦌) _⦋0⦌)
    (hx : edgeSource Y a = x) (hy : edgeTarget Y a = y) :
    ∃ w, (SSet.const (mapSpace.point Y a hx hy) : Δ[0] ⟶ mapSpace Y x y) =
      hoPullback.lift (a := SSet.const a) (b := 𝟙 Δ[0]) w :=
  ⟨_, (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)⟩

/-- The space of arrows of the fibre is the fibre, over the identity of `e`, of the map of spaces
of arrows. -/
theorem isPullback_mapSpace_fibre
    (hp : ∀ m, IsPullback (ι.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π.app m)
      (SSet.const e)) (x y : (X _⦋0⦌) _⦋0⦌) :
    IsPullback (mapSpace.map ι x y) (SSet.stdSimplex.isTerminalObj₀.from _)
      (mapSpaceMapOfEq π (app_fibre_eq hp x) (app_fibre_eq hp y))
      (SSet.const (mapSpace.idPoint ((Functor.const SimplexCategoryᵒᵖ).obj K) e)) := by
  obtain ⟨w, hw⟩ :=
    const_point ((Functor.const SimplexCategoryᵒᵖ).obj K) (x := e) (y := e) e rfl rfl
  rw [mapSpace.idPoint_eq_point]
  refine hw ▸ ?_
  have h₀ := isPullback_tensorHom_fibre (hp (op ⦋0⦌))
  exact isPullback_hoPullback_map_fibre e _ _ _ _ (hp (op ⦋1⦌)) h₀ w

/-- An arrow between points of the fibre whose image is the identity of `e` comes from the
fibre. -/
theorem exists_hoArrow_fibre [SSet.KanComplex K] [∀ m, Fibration (π.app m)]
    (hp : ∀ m, IsPullback (ι.app m) (SSet.stdSimplex.isTerminalObj₀.from _) (π.app m)
      (SSet.const e)) (u : HoArrow Z) {x y : (X _⦋0⦌) _⦋0⦌}
    (hs : u.src = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) x) (ht : u.tgt = (ι.app (op ⦋0⦌)).app (op ⦋0⦌) y)
    (h : u.map π = HoArrow.id e) : ∃ v : HoArrow X, v.src = x ∧ v.tgt = y ∧ v.map ι = u := by
  obtain ⟨a, b, c⟩ := u
  change a = _ at hs
  change b = _ at ht
  subst hs ht
  rw [hoArrow_map_eq π (app_fibre_eq hp x) (app_fibre_eq hp y)] at h
  have h' := eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj h).2)).2
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at h'
  have := fibration_tensorHom (π.app (op ⦋0⦌)) (π.app (op ⦋0⦌))
  have : Fibration (mapSpaceMapOfEq π (app_fibre_eq hp x) (app_fibre_eq hp y)) :=
    CobordismGeneral.Values.fibration_hoPullback_map _ _ _ _ _
  have := kanComplex_tensor K K
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have : SSet.KanComplex (mapSpace ((Functor.const SimplexCategoryᵒᵖ).obj K) e e) :=
    kanComplex_hoPullback (lift (𝟙 K) (𝟙 K)) (lift (SSet.const e) (SSet.const e))
  obtain ⟨a, ha⟩ := exists_π₀_mk_of_fibre (isPullback_mapSpace_fibre hp x y) v h'
  exact ⟨⟨x, y, SSet.π₀.mk a⟩, rfl, rfl, by
    rw [← ha]
    exact congrArg (fun c => (⟨_, _, c⟩ : HoArrow Z)) (SSet.mapπ₀_mk _ _)⟩

end MapSpace

end FusionFieldTheory.Converse

end FurtherTheory.FusionLoops
