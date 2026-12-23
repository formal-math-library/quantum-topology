/-
A linear equivalence of the gadget keeps the vertices of the simple representations.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Rigidity
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Linear equivalences of the gadget

The representations of the gadget quiver over a semisimple tensor category have their simple
objects at single vertices. Those at the further vertex are the projective ones. The others are
told apart by their extensions by simple objects at the further vertex: the dimension of the space
of extensions is bounded by the number of arrows from the node to the further vertex, and the free
completion attains the bound. So every linear equivalence of the category of representations keeps
the vertex of every simple representation, and then of all representations.

* `FurtherProofs.TVRT.Multifusion.projective_iff_of_simple`: the projective simple objects.
* `FurtherProofs.TVRT.Multifusion.isSupported_obj_of_simple`: simple objects keep their vertex.
* `FurtherProofs.TVRT.Multifusion.isZero_obj`: representations vanishing at a vertex.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat FieldTheoryResults.Spherical.Gadget

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {n : ℕ} {G : C.carrier}
  {f : Fin n → (G ⊗ G ⟶ G)}

attribute [local instance] abelianCarrier preservesFiniteColimits_tensorLeft

/-- A simple representation has a simple object at its vertex. -/
theorem simple_obj_of_isSupported {X : Rep G f} {p : Vert n} (hX : X.IsSupported p) [Simple X] :
    Simple (X.obj p) := by
  refine ⟨fun {Y} g hg => ?_⟩
  have hY := Rep.isSupported_single (G := G) (f := f) p Y
  let e : (Rep.single (G := G) (f := f) p Y).obj p ≅ Y := eqToIso (Rep.single_obj_self p Y)
  let φ : Rep.single p Y ⟶ X := Rep.fromSupported hY (e.hom ≫ g) fun _ => hX.isZero_of_lt
  have hφ : φ.app p = e.hom ≫ g := Rep.fromSupported_app ..
  have : Mono φ := ⟨fun a b h => hY.hom_ext_tgt (by
    have h' := congrArg (fun t => Rep.Hom.app t p) h
    simp only [Rep.comp_app, hφ] at h'
    rwa [cancel_mono] at h')⟩
  have h0 : φ = 0 ↔ g = 0 := by
    refine ⟨fun h => ?_, fun h => hY.hom_ext_src (by rw [hφ, h, comp_zero, Rep.zero_app])⟩
    rw [← cancel_epi e.hom, ← hφ, h, Rep.zero_app, comp_zero]
  have hi : IsIso φ ↔ IsIso g := by
    refine ⟨fun h => ?_, fun h => Rep.isIso_of_app _ fun q => ?_⟩
    · have : IsIso (φ.app p) := ((Rep.ev p).mapIso (asIso φ)).isIso_hom
      rw [hφ] at this
      exact IsIso.of_isIso_comp_left e.hom g
    · by_cases hq : q = p
      · subst hq
        rw [hφ]
        infer_instance
      · exact isIso_of_source_target_iso_zero _ (hY q hq).isoZero (hX q hq).isoZero
  rw [← hi, Simple.mono_isIso_iff_nonzero φ, ne_eq, h0]

/-- A representation supported at one vertex with a simple object there is simple. -/
theorem simple_of_isSupported {X : Rep G f} {p : Vert n} (hX : X.IsSupported p)
    [Simple (X.obj p)] : Simple X := by
  refine ⟨fun {Y} φ hφ => ⟨fun hi h0 => ?_, fun h0 => Rep.isIso_of_app _ fun q => ?_⟩⟩
  · have h : φ.app p = 0 := congrArg (fun t => Rep.Hom.app t p) h0
    have : IsIso (φ.app p) := ((Rep.ev p).mapIso (asIso φ)).isIso_hom
    exact id_nonzero (X.obj p) (by rw [← IsIso.inv_hom_id (φ.app p)]; simp [h])
  · have := Rep.mono_app φ q
    by_cases hq : q = p
    · subst hq
      exact isIso_of_mono_of_nonzero fun h => h0 (hX.hom_ext_tgt h)
    · exact isIso_of_source_target_iso_zero _ (IsZero.of_mono (φ.app q) (hX q hq)).isoZero
        (hX q hq).isoZero

variable [IsSemisimple C.carrier]

/-- A representation supported at the further vertex is projective. -/
theorem projective_of_isSupported_top {X : Rep G f} (hX : X.IsSupported .top) : Projective X := by
  refine ⟨fun {E Y} φ e he => ?_⟩
  have := projective_of_isSemisimple_of_isLocallyFinite k (X.obj .top)
  have := Rep.epi_app e .top
  refine ⟨Rep.fromSupported hX (Projective.factorThru (φ.app .top) (e.app .top))
    fun r hr => absurd hr (not_lt.2 (Vert.depth_le r)), hX.hom_ext_src ?_⟩
  rw [Rep.comp_app, Rep.fromSupported_app, Projective.factorThru_comp]

/-- The free completion of a representation maps onto it. -/
def ofHat [HasFiniteBiproducts C.carrier] (S : Rep G f) : Rep.hat S ⟶ S :=
  Rep.hatDesc (fun _ => 𝟙 _) (fun _ => by simp) fun _ => by simp

omit [IsSemisimple C.carrier] in
/-- The free completion of a representation vanishing at the further vertex maps onto it. -/
theorem epi_ofHat [HasFiniteBiproducts C.carrier] {S : Rep G f} (hS : IsZero (S.obj .top)) :
    Epi (ofHat S) :=
  ⟨fun _ _ h => Rep.hom_ext fun
    | .node r => (Category.id_comp _).symm.trans
        ((congrArg (fun t => Rep.Hom.app t (.node r)) h).trans (Category.id_comp _))
    | .top => hS.eq_of_src _ _⟩

omit [IsSemisimple C.carrier] in
/-- A simple representation supported at a node is not projective. -/
theorem not_projective_of_isSupported_node {S : Rep G f} {u : Node n}
    (hS : S.IsSupported (.node u)) [Simple S] : ¬ Projective S := fun _ => by
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have htop : IsZero (S.obj .top) := hS .top (by simp)
  have := epi_ofHat htop
  let s : S ⟶ Rep.hat S := Projective.factorThru (𝟙 S) (ofHat S)
  have hs : s.app (.node u) = 𝟙 _ :=
    (Category.comp_id _).symm.trans (congrArg (fun t => Rep.Hom.app t (.node u))
      (Projective.factorThru_comp (𝟙 S) (ofHat S)))
  let b := fun e : (r : Node n) × Fin r.weight => S.obj (.node e.1)
  have h : biproduct.ι b ⟨u, ⟨0, u.weight_pos⟩⟩ = 0 := by
    have h := s.comm_mark u ⟨0, u.weight_pos⟩
    rw [hs, htop.eq_of_tgt (S.mark u _) 0, zero_comp] at h
    exact (Category.id_comp _).symm.trans h
  refine Simple.not_isZero S (Rep.isZero_of_obj fun p => ?_)
  by_cases hp : p = .node u
  · subst hp
    rw [IsZero.iff_id_eq_zero]
    exact (biproduct.ι_π_self b ⟨u, ⟨0, u.weight_pos⟩⟩).symm.trans (by rw [h, zero_comp])
  · exact hS p hp

/-- The projective simple representations are those supported at the further vertex. -/
theorem projective_iff_of_simple {S : Rep G f} [Simple S] : Projective S ↔ S.IsSupported .top := by
  refine ⟨fun h => ?_, projective_of_isSupported_top⟩
  obtain ⟨u | _, hu⟩ := Rep.exists_supported_of_simple (X := S)
  · exact absurd h (not_projective_of_isSupported_node hu)
  · exact hu

omit [IsSemisimple C.carrier] in
/-- The morphisms between representations supported at one vertex have the dimension of those
between their objects there. -/
theorem finrank_hom_of_isSupported {X Y : Rep G f} {p : Vert n} (hX : X.IsSupported p)
    (hY : Y.IsSupported p) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (X.obj p ⟶ Y.obj p) :=
  (LinearEquiv.ofBijective ((Rep.ev p).mapLinearMap k : (X ⟶ Y) →ₗ[k] _)
    (Rep.homEquivOfSupported hX hY).bijective).finrank_eq

omit [IsSemisimple C.carrier] in
/-- The morphisms between two simple objects have at most the dimension of the endomorphisms of
the second. -/
theorem finrank_hom_le_end (x y : C.carrier) [Simple x] [Simple y] :
    Module.finrank k (x ⟶ y) ≤ Module.finrank k (y ⟶ y) := by
  by_cases h : ∃ g : x ⟶ y, g ≠ 0
  · obtain ⟨g, hg⟩ := h
    have : IsIso g := isIso_of_hom_simple hg
    exact (Linear.homCongr k (asIso g) (Iso.refl y)).finrank_eq.le
  · have : Subsingleton (x ⟶ y) := ⟨fun a b => by
      rw [not_not.1 fun ha => h ⟨a, ha⟩, not_not.1 fun hb => h ⟨b, hb⟩]⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _

/-- The arrows from a node to the further vertex bound the extensions of a simple representation
at that node by a simple representation at the further vertex. -/
theorem finrank_le_of_extension {K X S T : Rep G f} {v : Node n} (hS : S.IsSupported (.node v))
    [Simple S] (hT : T.IsSupported .top) [Simple T] {i : K ⟶ X} {q : X ⟶ S} [Epi q]
    {w : i ≫ q = 0} (hi : IsLimit (KernelFork.ofι i w)) (h0 : ∀ φ : X ⟶ T, φ = 0) :
    Module.finrank k (K ⟶ T) ≤ v.weight * Module.finrank k (T ⟶ T) := by
  have hl : ∀ (p : Vert n) {Y : C.carrier} (g : Y ⟶ X.obj p), g ≫ q.app p = 0 →
      ∃ l, l ≫ i.app p = g := fun p Y g hg => by
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (KernelFork.mapIsLimit _ hi (Rep.ev p)) g hg
    exact ⟨l, hl⟩
  have : Mono i := mono_of_isLimit_fork hi
  have htop : IsIso (i.app .top) := by
    have := Rep.mono_app i .top
    obtain ⟨l, hl⟩ := hl .top (𝟙 _) ((hS .top (by simp)).eq_of_tgt _ _)
    have : IsSplitEpi (i.app .top) := ⟨⟨l, hl⟩⟩
    exact isIso_of_mono_of_isSplitEpi _
  have := Rep.epi_app q (.node v)
  have := projective_of_isSemisimple_of_isLocallyFinite k (S.obj (.node v))
  let s := Projective.factorThru (𝟙 _) (q.app (.node v))
  have hs : s ≫ q.app (.node v) = 𝟙 _ := Projective.factorThru_comp _ _
  let R : (K ⟶ T) →ₗ[k] (Fin v.weight → (S.obj (.node v) ⟶ T.obj .top)) :=
    { toFun := fun h j => s ≫ X.mark v j ≫ inv (i.app .top) ≫ h.app .top
      map_add' := fun h h' => funext fun j => by simp
      map_smul' := fun r h => funext fun j => by simp }
  have hR : Function.Injective R := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    let h' := inv (i.app .top) ≫ h.app .top
    have h₁ : ∀ (r : Node n) (j : Fin r.weight), i.app (.node r) ≫ X.mark r j ≫ h' = 0 :=
      fun r j => by
        rw [← Category.assoc, i.comm_mark, Category.assoc, IsIso.hom_inv_id_assoc, ← h.comm_mark,
          (hT (.node r) (by simp)).eq_of_tgt (h.app _) 0, zero_comp]
    have h₂ : ∀ (r : Node n) (j : Fin r.weight), X.mark r j ≫ h' = 0 := fun r j => by
      by_cases hr : r = v
      · subst hr
        obtain ⟨l, hl⟩ := hl (.node r) (𝟙 _ - q.app (.node r) ≫ s) (by simp [hs])
        have h₃ : s ≫ X.mark r j ≫ h' = 0 := congrFun hh j
        calc X.mark r j ≫ h' = (𝟙 _ - q.app (.node r) ≫ s) ≫ X.mark r j ≫ h' := by
              rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, h₃, comp_zero, sub_zero]
          _ = 0 := by rw [← hl, Category.assoc, h₁, comp_zero]
      · obtain ⟨l, hl⟩ := hl (.node r) (𝟙 _) ((hS (.node r) (by simpa using hr)).eq_of_tgt _ _)
        rw [← Category.id_comp (X.mark r j), ← hl, Category.assoc, Category.assoc, h₁, comp_zero]
    let φ : X ⟶ T := Rep.toSupported hT h'
      (fun e => by rw [Rep.spot_of_ne _ (by simp), comp_zero])
      (fun e => by rw [Rep.spot_of_ne _ (by simp), comp_zero])
      (fun r j => by rw [Rep.spot_self, h₂])
    have hφ : φ.app .top = h' := Rep.toSupported_app ..
    refine hT.hom_ext_tgt ?_
    rw [← cancel_epi (inv (i.app .top)), Rep.zero_app, comp_zero]
    exact hφ.symm.trans (by rw [h0 φ, Rep.zero_app])
  have := simple_obj_of_isSupported hS
  have := simple_obj_of_isSupported hT
  have := C.isFiniteAbelian.finite_hom (S.obj (.node v)) (T.obj .top)
  refine (LinearMap.finrank_le_finrank_of_injective hR).trans ?_
  rw [Module.finrank_pi_fintype, finrank_hom_of_isSupported hT hT]
  exact (Finset.sum_le_card_nsmul _ _ _ fun _ _ => finrank_hom_le_end _ _).trans (by simp)

omit [IsSemisimple C.carrier] in
/-- The free completion of a representation supported at a node attains that bound: the kernel of
its projection has as many morphisms to the object at the node, placed at the further vertex. -/
theorem le_finrank_of_hat [HasFiniteBiproducts C.carrier] {S T : Rep G f} {u : Node n}
    (hS : S.IsSupported (.node u)) (hT : T.IsSupported .top) (e : S.obj (.node u) ≅ T.obj .top) :
    u.weight * Module.finrank k (T ⟶ T) ≤ Module.finrank k (Rep.kernelRep (ofHat S) ⟶ T) := by
  classical
  let K := Rep.kernelRep (ofHat S)
  have htop : IsZero (S.obj .top) := hS .top (by simp)
  have hK : K.IsSupported .top := fun p hp => by
    rcases p with r | _
    · have : IsIso ((ofHat S).app (.node r)) := inferInstanceAs (IsIso (𝟙 _))
      exact isZero_kernel_of_mono _
    · exact absurd rfl hp
  let b := fun e : (r : Node n) × Fin r.weight => S.obj (.node e.1)
  let L : (Fin u.weight → (T.obj .top ⟶ T.obj .top)) →ₗ[k] (K.obj .top ⟶ T.obj .top) :=
    { toFun := fun v => kernel.ι ((ofHat S).app .top) ≫
        ∑ j, biproduct.π b ⟨u, j⟩ ≫ e.hom ≫ v j
      map_add' := fun v v' => by
        simp [Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, Linear.comp_smul, RingHom.id_apply, ← Finset.smul_sum] }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    funext j
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (kernelIsKernel ((ofHat S).app .top))
      (biproduct.ι b ⟨u, j⟩) (htop.eq_of_tgt _ _)
    have h := congrArg (fun t => e.inv ≫ l ≫ t) hv
    have hl' : l ≫ kernel.ι ((ofHat S).app .top) = biproduct.ι b ⟨u, j⟩ := hl
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, comp_zero, reassoc_of% hl',
      Preadditive.comp_sum] at h
    rw [Finset.sum_eq_single j (fun i _ hij => by
      rw [biproduct.ι_π_ne_assoc _ (fun e => hij (by simpa using e.symm)), zero_comp, comp_zero])
      (by simp)] at h
    simpa using h
  have := C.isFiniteAbelian.finite_hom (K.obj .top) (T.obj .top)
  have := C.isFiniteAbelian.finite_hom (T.obj .top) (T.obj .top)
  have h := LinearMap.finrank_le_finrank_of_injective hL
  rw [finrank_hom_of_isSupported hK hT, finrank_hom_of_isSupported hT hT]
  refine le_trans (le_of_eq ?_) h
  simp [Module.finrank_pi_fintype]

/-- An equivalence of the gadget keeps the simple representations at the further vertex. -/
theorem isSupported_top_obj_iff (θ : Rep G f ⥤ Rep G f) [θ.IsEquivalence] {S : Rep G f}
    [Simple S] [Simple (θ.obj S)] : (θ.obj S).IsSupported .top ↔ S.IsSupported .top := by
  rw [← projective_iff_of_simple, ← projective_iff_of_simple]
  exact θ.asEquivalence.map_projective_iff S

/-- A linear equivalence of the gadget does not diminish the number of arrows from the vertex of a
simple representation to the further vertex. -/
theorem weight_le_of_isSupported (θ : Rep G f ⥤ Rep G f) [θ.IsEquivalence] [θ.Additive]
    [θ.Linear k] {S : Rep G f} [Simple S] {u v : Node n} (hS : S.IsSupported (.node u))
    (hθ : (θ.obj S).IsSupported (.node v)) : u.weight ≤ v.weight := by
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have := simple_obj_of_isSupported hS
  let T : Rep G f := Rep.single .top (S.obj (.node u))
  have hT : T.IsSupported .top := Rep.isSupported_single _ _
  let e : S.obj (.node u) ≅ T.obj .top := eqToIso (Rep.single_obj_self .top _).symm
  have : Simple (T.obj .top) := Simple.of_iso e.symm
  have : Simple T := simple_of_isSupported hT
  have : Simple (θ.obj S) := simple_obj θ S
  have : Simple (θ.obj T) := simple_obj θ T
  have := epi_ofHat (hS .top (by simp))
  have hfin : ∀ X Y : Rep G f, Module.finrank k (X ⟶ Y) = Module.finrank k (θ.obj X ⟶ θ.obj Y) :=
    fun X Y => (LinearEquiv.ofBijective (θ.mapLinearMap k : (X ⟶ Y) →ₗ[k] _)
      ⟨θ.map_injective, fun ψ => ⟨θ.preimage ψ, θ.map_preimage ψ⟩⟩).finrank_eq
  have h := finrank_le_of_extension hθ ((isSupported_top_obj_iff θ).2 hT)
    (w := by rw [← θ.map_comp, KernelFork.condition, θ.map_zero])
    (KernelFork.mapIsLimit _ (Rep.kernelForkIsLimit (ofHat S)) θ) fun φ => by
      rw [← θ.map_preimage φ, show θ.preimage φ = 0 from Rep.hat_hom_ext fun r =>
        (hT (.node r) (by simp)).eq_of_tgt _ _, θ.map_zero]
  rw [← hfin, ← hfin] at h
  refine Nat.le_of_mul_le_mul_right ((le_finrank_of_hat hS hT e).trans h) ?_
  have := C.isFiniteAbelian.finite_hom (T.obj .top) (T.obj .top)
  have : Nontrivial (T.obj .top ⟶ T.obj .top) := ⟨⟨𝟙 _, 0, id_nonzero _⟩⟩
  rw [finrank_hom_of_isSupported hT hT]
  exact Module.finrank_pos

/-- **A linear equivalence of the gadget keeps the vertices of the simple representations.** -/
theorem isSupported_obj_of_simple (θ : Rep G f ⥤ Rep G f) [θ.IsEquivalence] [θ.Additive]
    [θ.Linear k] {S : Rep G f} [Simple S] {p : Vert n} (hS : S.IsSupported p) :
    (θ.obj S).IsSupported p := by
  have : Simple (θ.obj S) := simple_obj θ S
  rcases p with u | _
  swap
  · exact (isSupported_top_obj_iff θ).2 hS
  obtain ⟨v | _, hv⟩ := Rep.exists_supported_of_simple (X := θ.obj S)
  swap
  · exact absurd ((isSupported_top_obj_iff θ).1 hv (.node u) (by simp))
      (have := simple_obj_of_isSupported hS; Simple.not_isZero _)
  have : θ.asEquivalence.functor.Additive := ‹θ.Additive›
  have : θ.asEquivalence.functor.Linear k := ‹θ.Linear k›
  have : θ.inv.Additive := θ.asEquivalence.inverse_additive
  have : θ.inv.Linear k := θ.asEquivalence.inverseLinear k
  have h : (θ.inv.obj (θ.obj S)).IsSupported (.node u) := fun q hq =>
    (hS q hq).of_iso ((Rep.ev q).mapIso (θ.asEquivalence.unitIso.app S).symm)
  rwa [Node.weight_injective ((weight_le_of_isSupported θ hS hv).antisymm
    (weight_le_of_isSupported θ.inv hv h))]

/-- A linear equivalence of the gadget sends a representation vanishing at a vertex to one
vanishing there. -/
theorem isZero_obj (hG : Detects G) (θ : Rep G f ⥤ Rep G f) [θ.IsEquivalence] [θ.Additive]
    [θ.Linear k] {X : Rep G f} {p : Vert n} (hX : IsZero (X.obj p)) :
    IsZero ((θ.obj X).obj p) := by
  let F : Rep G f ⥤ C.carrier := θ ⋙ Rep.ev p
  change IsZero (F.obj X)
  have hlen : HasFiniteLength X := (isFiniteAbelian_rep f hG).hasFiniteLength X
  revert hX
  induction hlen with
  | zero X h => exact fun _ => F.map_isZero h
  | @step X' Y Q i q hw hi hq _ hQ ih =>
    intro hY
    have hX' : IsZero (X'.obj p) :=
      have := Rep.mono_app i p
      IsZero.of_mono (i.app p) hY
    have : Epi q := epi_of_isColimit_cofork hq.some
    have hQp : IsZero (Q.obj p) :=
      have := Rep.epi_app q p
      IsZero.of_epi (q.app p) hY
    obtain ⟨r, hr⟩ := Rep.exists_supported_of_simple (X := Q)
    have hQθ : IsZero (F.obj Q) := by
      refine isSupported_obj_of_simple θ hr p fun h => ?_
      subst h
      exact (have := simple_obj_of_isSupported hr; Simple.not_isZero _) hQp
    have hcolim := CokernelCofork.mapIsColimit _ (CokernelCofork.mapIsColimit _ hq.some θ)
      (Rep.ev p)
    rw [IsZero.iff_id_eq_zero]
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hcolim (𝟙 (F.obj Y))
      ((ih hX').eq_of_src _ _)
    exact hl.symm.trans (by rw [hQθ.eq_of_src l 0]; exact comp_zero)

end

end FurtherProofs.TVRT.Multifusion
