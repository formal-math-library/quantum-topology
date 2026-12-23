import Canon.Lemmas.FurtherTheory.SetCentres.ColourExtension

/-!
# Actions by all maps

A functor to sets on the envelope of the operad of left modules that turns disjoint unions into
products is a monoid acting on a set.  The monoid *acts by all maps* when every map of the set to
itself is the action of exactly one element.  To such an action there is exactly one map from
every action that is the identity on the set: it is final among the actions on the set.

## Main definitions and results

* `FurtherTheory.SetCentres.ActsByAll`: the condition.
* `FurtherTheory.SetCentres.ActsByAll.of_iso`: it only depends on the functor up to isomorphism.
* `FurtherTheory.SetCentres.act`: the action of an element on the set.
* `FurtherTheory.SetCentres.actsByAll_iff_bijective_act`: acting by all maps, the elements are the
  maps.
* `FurtherTheory.SetCentres.act_product`: products act by composites.
* `FurtherTheory.SetCentres.ActsByAll.exists_hom`, `FurtherTheory.SetCentres.ActsByAll.hom_ext`:
  the map exists and is unique.
-/

universe w

open CategoryTheory ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

variable {L L' : ModuleFamily.{w} ⥤ Type}

/-- Every map of the value at the module colour to itself is the action of exactly one element of
the value at the algebra colour. -/
def ActsByAll (L : ModuleFamily.{w} ⥤ Type) : Prop :=
  ∀ α : L.obj ModuleFamily.module → L.obj ModuleFamily.module,
    ∃! a : L.obj ModuleFamily.algebra, ∀ z : L.obj ModuleFamily.actingPair,
      L.map ModuleFamily.toAlgebra z = a → L.map actPair z = α (L.map toModule z)

/-- Isomorphic functors act by all maps together. -/
theorem ActsByAll.of_iso (h : ActsByAll L) (e : L ≅ L') : ActsByAll L' := by
  intro α
  have hi : ∀ X (x : L.obj X), e.inv.app X (e.hom.app X x) = x := fun X x =>
    ConcreteCategory.congr_hom (e.hom_inv_id_app X) x
  have hh : ∀ X (x : L'.obj X), e.hom.app X (e.inv.app X x) = x := fun X x =>
    ConcreteCategory.congr_hom (e.inv_hom_id_app X) x
  obtain ⟨a, ha, hu⟩ := h fun m => e.inv.app _ (α (e.hom.app _ m))
  refine ⟨e.hom.app _ a, fun z hz => ?_, fun b hb => ?_⟩
  · have h₁ := ha (e.inv.app _ z) (by
      rw [← NatTrans.naturality_apply, hz, hi])
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hh] at h₁
    rw [← hh _ (L'.map actPair z), h₁, hh]
  · have h₁ : e.inv.app _ b = a := hu _ fun z hz => by
      have h₂ := hb (e.hom.app _ z) (by rw [← NatTrans.naturality_apply, hz, hh])
      rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h₂
      rw [← h₂, hi]
    rw [← h₁, hh]

variable (hL : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L)
  (hL' : IsSegal ModuleFamily.indexFunctor moduleCoCartesian L')

include hL in
/-- The value at the pair of the two colours is the product of those at the colours. -/
theorem bijective_actingPair :
    Function.Bijective fun z => (L.map ModuleFamily.toAlgebra z, L.map toModule z) :=
  bijective_pair hL ModuleFamily.toAlgebra toModule ModuleFamily.isCoCartesianEdge_toAlgebra
    moduleCoCartesian_toModule (Fin.forall_fin_two.2 ⟨iff_of_true (Option.some_ne_none _) rfl,
      iff_of_false (fun h => h rfl) (Option.some_ne_none _)⟩)

/-- The action of the value at the algebra colour on the value at the module colour. -/
def act (a : L.obj ModuleFamily.algebra) (m : L.obj ModuleFamily.module) :
    L.obj ModuleFamily.module :=
  L.map actPair ((Equiv.ofBijective _ (bijective_actingPair hL)).symm (a, m))

/-- The action on the two parts of an element of the value at the pair. -/
theorem act_eq (z : L.obj ModuleFamily.actingPair) :
    act hL (L.map ModuleFamily.toAlgebra z) (L.map toModule z) = L.map actPair z :=
  congrArg (L.map actPair)
    ((Equiv.ofBijective _ (bijective_actingPair hL)).symm_apply_apply z)

include hL in
/-- Every element of the value at the algebra colour acts by a map. -/
theorem exists_action (a : L.obj ModuleFamily.algebra) :
    ∃ α : L.obj ModuleFamily.module → L.obj ModuleFamily.module,
      ∀ z : L.obj ModuleFamily.actingPair,
      L.map ModuleFamily.toAlgebra z = a → L.map actPair z = α (L.map toModule z) :=
  ⟨act hL a, fun z hz => hz ▸ (act_eq hL z).symm⟩

/-- An action is by all maps when it is a bijection from the value at the algebra colour to the
maps of the value at the module colour to itself. -/
theorem actsByAll_iff_bijective_act : ActsByAll L ↔ Function.Bijective (act hL) := by
  have key : ∀ a α, (∀ z, L.map ModuleFamily.toAlgebra z = a →
      L.map actPair z = α (L.map toModule z)) ↔ act hL a = α := fun a α => by
    refine ⟨fun h => funext fun m => ?_, fun h z hz => h ▸ hz ▸ (act_eq hL z).symm⟩
    obtain ⟨z, hz⟩ := (bijective_actingPair hL).2 (a, m)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    exact (act_eq hL z).trans (h z rfl)
  exact (forall_congr' fun α => existsUnique_congr fun a => key a α).trans
    (Function.bijective_iff_existsUnique _).symm

/-- A product in the value at the algebra colour acts by the composite. -/
theorem act_product {X : ModuleFamily.{w}} {f g h : X ⟶ ModuleFamily.algebra}
    (hf : f.1.1.fibre (0 : Fin 1) = g.1.1.fibre (0 : Fin 1) ++ h.1.1.fibre (0 : Fin 1))
    (x : L.obj X) : act hL (L.map f x) = act hL (L.map g x) ∘ act hL (L.map h x) := by
  funext m
  obtain ⟨x, rfl⟩ := (bijective_collect hL X).2 x
  obtain ⟨d, e, hd, he, hb⟩ := exists_addModule.{w} X.points
  obtain ⟨y, hy⟩ := (hb L hL).2 (x, m)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hy
  have hact : ∀ (G : pointFamily.{w} (addModule X.points) ⟶ ModuleFamily.actingPair)
      (k : X ⟶ ModuleFamily.algebra)
      (b : pointFamily.{w} (addModule X.points) ⟶ ModuleFamily.module),
      G.1.1.fibre (0 : Fin 2) = (k.1.1.fibre (0 : Fin 1)).map Fin.castSucc →
      G.1.1.fibre (1 : Fin 2) = b.1.1.fibre (0 : Fin 1) →
      act hL (L.map k (L.map (collect X) (L.map d y))) (L.map b y) = L.map (G ≫ actPair) y :=
    fun G k b h₀ h₁ => by
      have hk : G ≫ ModuleFamily.toAlgebra = d ≫ collect X ≫ k := by
        refine hom_ext_fibre fun (j : Fin 1) => ?_
        rw [Subsingleton.elim j 0]
        refine (List.flatMap_singleton _ _).trans (h₀.trans ?_)
        change _ = ((k.1.1.fibre (0 : Fin 1)).flatMap fun i => [i]).flatMap d.1.1.fibre
        rw [List.flatMap_singleton', funext hd]
        exact List.map_eq_flatMap
      have hb : G ≫ toModule = b := hom_ext_fibre fun (j : Fin 1) => by
        rw [Subsingleton.elim j 0]
        exact (List.flatMap_singleton _ _).trans h₁
      rw [← hb, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← hk, Functor.map_comp_apply,
        Functor.map_comp_apply, Functor.map_comp_apply, act_eq]
  have hu : ∀ {i : Fin X.points.1} {k : X ⟶ ModuleFamily.algebra},
      i ∈ k.1.1.fibre (0 : Fin 1) → i ∉ X.points.2 := fun {i k} h h' =>
    k.1.1.mem_of_map_eq h' ((k.1.1.mem_fibre i (0 : Fin 1)).1 h)
  have hn := f.1.1.nodup_fibre (0 : Fin 1)
  obtain ⟨F, hF₀, hF₁⟩ := exists_hom_addModule.{w} (f.1.1.fibre (0 : Fin 1)) []
    (fun i hi => hu ((List.mem_append.1 hi).resolve_right List.not_mem_nil))
    ((List.append_nil _).symm ▸ hn)
  obtain ⟨H, hH₀, hH₁⟩ := exists_hom_addModule.{w} (h.1.1.fibre (0 : Fin 1)) []
    (fun i hi => hu ((List.mem_append.1 hi).resolve_right List.not_mem_nil))
    ((List.append_nil _).symm ▸ h.1.1.nodup_fibre (0 : Fin 1))
  obtain ⟨G, hG₀, hG₁⟩ := exists_hom_addModule.{w} (g.1.1.fibre (0 : Fin 1))
    (h.1.1.fibre (0 : Fin 1)) (fun i hi => (List.mem_append.1 hi).elim hu hu) (hf ▸ hn)
  have hp : ∀ K : pointFamily.{w} (addModule X.points) ⟶ ModuleFamily.actingPair,
      (K ≫ actPair).1.1.fibre (0 : Fin 1) = K.1.1.fibre (0 : Fin 2) ++ K.1.1.fibre (1 : Fin 2) :=
    fun K => congrArg (K.1.1.fibre (0 : Fin 2) ++ ·) (List.append_nil _)
  have hFG : F ≫ actPair = G ≫ actPair := hom_ext_fibre fun (j : Fin 1) => by
    rw [Subsingleton.elim j 0, hp, hp, hF₀, hF₁, hG₀, hG₁, hf, List.map_append]
    exact List.append_assoc _ _ _
  refine (hact F f e hF₀ (hF₁.trans he.symm)).trans ?_
  rw [hFG, ← hact G g (H ≫ actPair) hG₀ (hG₁.trans ((hp H).trans (congrArg₂ _ hH₀ hH₁)).symm),
    ← hact H h e hH₀ (hH₁.trans he.symm)]
  rfl

include hL hL' in
/-- A bijection of the values at the module colour extends to a map to an action by all maps. -/
theorem ActsByAll.exists_hom (h : ActsByAll L')
    (v : L.obj ModuleFamily.module ⟶ L'.obj ModuleFamily.module) (hv : Function.Bijective v) :
    ∃ t : L ⟶ L', t.app ModuleFamily.module = v := by
  obtain ⟨w, hwv, hvw⟩ := Function.bijective_iff_has_inverse.1 hv
  choose α hα using exists_action hL
  choose u hu hu' using fun a => h fun m => v (α a (w m))
  obtain ⟨t, -, ht⟩ := exists_hom_of_colours hL hL' (↾u) v hv.2 (fun z z' hz hz' => by
    refine Eq.trans ?_ (hu (L.map ModuleFamily.toAlgebra z) z' hz.symm).symm
    rw [← hz', hwv]
    exact congrArg v (hα _ z rfl)) fun a b hab => by
      obtain ⟨β, hβ⟩ := exists_action hL' a
      refine (h β).unique hβ fun z hz => ?_
      obtain ⟨y, hy⟩ := (bijective_actingPair hL').2 (a, L'.map toModule z)
      have hy₁ : L'.map ModuleFamily.toAlgebra y = a := congrArg Prod.fst hy
      have hy₂ : L'.map toModule y = L'.map toModule z := congrArg Prod.snd hy
      rw [← hab y z hy₁ hz hy₂, hβ y hy₁, hy₂]
  exact ⟨t, ht⟩

include hL hL' in
/-- Maps to an action by all maps that agree and are surjective at the module colour are equal. -/
theorem ActsByAll.hom_ext (h : ActsByAll L') {t t' : L ⟶ L'}
    (ht : t.app ModuleFamily.module = t'.app ModuleFamily.module)
    (hs : Function.Surjective (t.app ModuleFamily.module)) : t = t' := by
  refine hom_ext_of_colours hL hL' (ConcreteCategory.hom_ext _ _ fun a => ?_) ht
  obtain ⟨w, hw⟩ := hs.hasRightInverse
  obtain ⟨α, hα⟩ := exists_action hL a
  have key : ∀ s : L ⟶ L', s.app ModuleFamily.module = t.app ModuleFamily.module →
      ∀ z, L'.map ModuleFamily.toAlgebra z = s.app _ a →
        L'.map actPair z = t.app ModuleFamily.module (α (w (L'.map toModule z))) :=
      fun s e z hz => by
    obtain ⟨y, hy⟩ := (bijective_actingPair hL).2 (a, w (L'.map toModule z))
    have hy₁ : L.map ModuleFamily.toAlgebra y = a := congrArg Prod.fst hy
    have hy₂ : L.map toModule y = w (L'.map toModule z) := congrArg Prod.snd hy
    have hyz : s.app _ y = z := (bijective_actingPair hL').1 (Prod.ext
      ((NatTrans.naturality_apply s _ y).symm.trans ((congrArg (s.app _) hy₁).trans hz.symm))
      ((NatTrans.naturality_apply s _ y).symm.trans ((congrArg (s.app _) hy₂).trans
        ((congrArg (fun f => f (w (L'.map toModule z))) e).trans (hw _)))))
    rw [← hyz, ← NatTrans.naturality_apply, hα y hy₁, hyz, hy₂, e]
  exact (h fun m => t.app ModuleFamily.module (α (w m))).unique (key t rfl) (key t' ht.symm)

end FurtherTheory.SetCentres

end
