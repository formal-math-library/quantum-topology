import Canon.Lemmas.FurtherTheory.StolzTeichner.IsoOnto
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalInverse

/-!
# Cancelling isometries

An isometry of families over the identity of the parameters can be cancelled on the left.

## Main results

* `FurtherTheory.Bordism.Map.ext_onSurface`: a map of bordisms is determined by the map of the
  surfaces.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory

open CSManifold

section

variable {M P : CSManifold.{0}}

/-- The inclusion of an open subset in a larger one is an isomorphism onto an open subset. -/
theorem CSManifold.isIsoOnto_inclusion {U V : Opens M.space} (h : U ≤ V) :
    (M.inclusion h).IsIsoOnto (Opens.comap (M.incl V).toContinuousMap U) := by
  refine ⟨fun x => x.2, fun T f hf => ?_⟩
  have e := incl_comp_lift ((M.incl V).comp f) (U := U) hf
  refine ⟨((M.incl V).comp f).lift hf, incl_comp_injective
    ((congrArg (Hom.comp · (((M.incl V).comp f).lift hf)) (incl_comp_inclusion h)).trans e),
    fun g hg => incl_comp_injective (Eq.trans ?_ e.symm)⟩
  exact (congrArg (Hom.comp · g) (incl_comp_inclusion h)).symm.trans (congrArg (M.incl V).comp hg)

/-- Functions on a union of open subsets are equal if they are so on each of these. -/
theorem CSManifold.eq_of_onGlobal_inclusion {ι : Type*} {U : ι → Opens M.space}
    {s t : (M.sub (iSup U)).functions ⊤} (h : ∀ i, (M.inclusion (le_iSup U i)).onGlobal s =
      (M.inclusion (le_iSup U i)).onGlobal t) : s = t := by
  refine eq_of_locally_eq fun x _ => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
  refine ⟨_, le_top, hi, (isIsoOnto_inclusion (le_iSup U i)).bijective_onOpen.1 ?_⟩
  rw [Hom.onOpen_restrict, Hom.onOpen_restrict, h]

/-- Morphisms that are defined on open subsets and agree near each point of `A` agree near `A`. -/
theorem CSManifold.LocalHom.agreeNear_of_forall {κ κ' : LocalHom M P} {A : Set M.space}
    (h : ∀ x ∈ A, κ.AgreeNear {x} κ') : κ.AgreeNear A κ' := by
  choose U hU hU' hx e using h
  let V : Opens M.space := ⨆ x : A, U x.1 x.2
  have hV : V ≤ κ.domain := iSup_le fun x => hU x.1 x.2
  have hV' : V ≤ κ'.domain := iSup_le fun x => hU' x.1 x.2
  refine ⟨V, hV, hV', fun x hxA => Opens.mem_iSup.2 ⟨⟨x, hxA⟩, hx x hxA rfl⟩,
    Hom.ext_onGlobal fun c => eq_of_onGlobal_inclusion fun x => ?_⟩
  rw [← Hom.onGlobal_comp, ← Hom.onGlobal_comp, Hom.comp_assoc, Hom.comp_assoc,
    inclusion_comp_inclusion, inclusion_comp_inclusion, e]

end

variable {S S' T : CSManifold.{0}}

/-- Morphisms that become equal after an isometry agree near each point where they are equal. -/
theorem EuclideanFamily.Isometry.exists_comp_eq {Z Y : EuclideanFamily S} (φ : Isometry (.id S) Z Y)
    {l l' : Hom T Z.total} (h : φ.map.comp l = φ.map.comp l') {t : T.space} (ht : l t = l' t) :
    ∃ O : Opens T.space, t ∈ O ∧ l.comp (T.incl O) = l'.comp (T.incl O) := by
  obtain ⟨W, hW, U, hU⟩ := φ.exists_isIsoOnto (l t)
  let O : Opens T.space := Opens.comap l.toContinuousMap W ⊓ Opens.comap l'.toContinuousMap W
  have hl : ∀ x, l.comp (T.incl O) x ∈ W := fun x => x.2.1
  have hl' : ∀ x, l'.comp (T.incl O) x ∈ W := fun x => x.2.2
  have e (k : Hom T Z.total) (hk : ∀ x, k.comp (T.incl O) x ∈ W) :
      (φ.map.comp (Z.total.incl W)).comp ((k.comp (T.incl O)).lift hk) =
        (φ.map.comp k).comp (T.incl O) :=
    congrArg φ.map.comp (incl_comp_lift (k.comp (T.incl O)) hk)
  refine ⟨O, ⟨hW, show l' t ∈ W from ht ▸ hW⟩, ?_⟩
  rw [← incl_comp_lift _ hl, ← incl_comp_lift _ hl']
  exact congrArg (Z.total.incl W).comp ((hU.2 _ ((φ.map.comp l).comp (T.incl O))
    fun x => hU.1 ⟨l x.1, x.2.1⟩).unique (e l hl)
      ((e l' hl').trans (congrArg (Hom.comp · (T.incl O)) h.symm)))

/-- Maps of collars that agree near the core after an isometry that is injective on the positive
side agree near the core. -/
theorem Collar.agreeNear_of_comp {Y' : Collar S'} {Y : Collar S} {Z : EuclideanFamily S}
    {σ : LocalHom Y.total Z.total}
    (hσ : EuclideanFamily.IsIsometry (.id S) Y.toEuclideanFamily Z σ)
    (hi : InjOn σ.map (Subtype.val ⁻¹' (Y.plus : Set Y.total.space)))
    {κ κ' : LocalHom Y'.total Y.total} (h : κ.image Y'.plus ⊆ Y.plus)
    (h' : κ'.image Y'.plus ⊆ Y.plus)
    (e : (σ.comp κ).AgreeNear (range Y'.incl) (σ.comp κ')) :
    κ.AgreeNear (range Y'.incl) κ' := by
  obtain ⟨U, hU, hU', hY, e⟩ := e
  have hκ : U ≤ κ.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU hx)).1
  have hκ' : U ≤ κ'.domain := fun x hx => (LocalHom.mem_domain_comp.1 (hU' hx)).1
  have hk : ∀ x, κ.map.comp (Y'.total.inclusion hκ) x ∈ σ.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU x.2)).2
  have hk' : ∀ x, κ'.map.comp (Y'.total.inclusion hκ') x ∈ σ.domain := fun x =>
    (LocalHom.mem_domain_comp.1 (hU' x.2)).2
  let l := (κ.map.comp (Y'.total.inclusion hκ)).lift hk
  let l' := (κ'.map.comp (Y'.total.inclusion hκ')).lift hk'
  have e' : σ.map.comp l = σ.map.comp l' := (σ.comp_map_comp_inclusion κ hU hκ hk).symm.trans
    (e.trans (σ.comp_map_comp_inclusion κ' hU' hκ' hk'))
  have hplus (x : U) (hx : x.1 ∈ Y'.plus) : l x = l' x :=
    hi (h ⟨⟨x.1, hκ x.2⟩, hx, rfl⟩) (h' ⟨⟨x.1, hκ' x.2⟩, hx, rfl⟩)
      (congrArg (fun k : Hom (Y'.total.sub U) Z.total => k x) e')
  have hcore (x : U) (hx : x.1 ∈ range Y'.incl) : l x = l' x := by
    have hc : IsClosed {x : U | l x = l' x} :=
      isClosed_eq l.toContinuousMap.continuous l'.toContinuousMap.continuous
    refine hc.closure_subset_iff.2 (fun x hx => hplus x hx)
      (U.2.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_subset_closure_preimage
        (Y'.core_subset_closure hx).1)
  refine LocalHom.agreeNear_of_forall fun x hx => ?_
  obtain ⟨O, hO, eO⟩ := hσ.toIsometry.exists_comp_eq e' (hcore ⟨x, hY hx⟩ hx)
  have hOU : subImage O ≤ U := image_subset_iff.2 fun x _ => x.2
  have hO' : ∀ y, Y'.total.inclusion hOU y ∈ O := by
    rintro ⟨_, y, hy, rfl⟩
    exact hy
  have e'' : l.comp (Y'.total.inclusion hOU) = l'.comp (Y'.total.inclusion hOU) := by
    rw [← incl_comp_lift _ hO']
    exact congrArg (Hom.comp · ((Y'.total.inclusion hOU).lift hO')) eO
  have key {κ : LocalHom Y'.total Y.total} (hκ : U ≤ κ.domain)
      (hk : ∀ x, κ.map.comp (Y'.total.inclusion hκ) x ∈ σ.domain) :
      κ.map.comp (Y'.total.inclusion (hOU.trans hκ)) = (Y.total.incl σ.domain).comp
        (((κ.map.comp (Y'.total.inclusion hκ)).lift hk).comp (Y'.total.inclusion hOU)) := by
    rw [← Hom.comp_assoc, incl_comp_lift, Hom.comp_assoc, CSManifold.inclusion_comp_inclusion]
  exact ⟨subImage O, hOU.trans hκ, hOU.trans hκ', singleton_subset_iff.2 ⟨_, hO, rfl⟩,
    (key hκ hk).trans ((congrArg (Y.total.incl σ.domain).comp e'').trans (key hκ' hk').symm)⟩

/-- A map of bordisms is determined by the map of the surfaces. -/
theorem Bordism.Map.ext_onSurface {f : Hom S' S} {Y₀' Y₁' : Collar S'} {Y₀ Y₁ : Collar S}
    {B' : Bordism Y₀' Y₁'} {B : Bordism Y₀ Y₁} {φ ψ : Map f B' B} (h : φ.onSurface = ψ.onSurface) :
    φ = ψ := by
  refine Map.ext h (Collar.Map.ext ?_) (Collar.Map.ext ?_)
  · obtain ⟨κ, e, hκ⟩ := φ.onSource.exists_isMap
    obtain ⟨κ', e', hκ'⟩ := ψ.onSource.exists_isMap
    have h' := φ.incoming_comp.trans ((congrArg (Germ.comp · _) h).trans ψ.incoming_comp.symm)
    rw [e, e'] at h' ⊢
    exact Quot.sound (Collar.agreeNear_of_comp B.isIsometry_source B.injOn_source hκ.2.2.1
      hκ'.2.2.1 (Germ.mk_eq_mk_iff.1 h'))
  · obtain ⟨κ, e, hκ⟩ := φ.onTarget.exists_isMap
    obtain ⟨κ', e', hκ'⟩ := ψ.onTarget.exists_isMap
    have h' := φ.outgoing_comp.trans ((congrArg (Germ.comp · _) h).trans ψ.outgoing_comp.symm)
    rw [e, e'] at h' ⊢
    exact Quot.sound (Collar.agreeNear_of_comp B.isIsometry_target B.injOn_target hκ.2.2.1
      hκ'.2.2.1 (Germ.mk_eq_mk_iff.1 h'))

end FurtherTheory

end
