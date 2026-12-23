import Canon.Lemmas.InfinityCat.CoherentFamily

/-!
# Values of a family on the chains of paths of chains outside it

Let a coherent family be given on a simplicial subset `A` of a nerve.  It has a value on a chain
of paths in any chain of the category, as soon as the vertices of the paths span a chain in `A`;
and on a composite of two such chains of paths the composite of the values, which does not depend
on where the composite is cut.

## Main definitions and results

* `CoherentNerve.Family.IsKnown`, `CoherentNerve.Family.value`, with `value_comp`, `value_push`;
* `CoherentNerve.Family.IsSplit`, `CoherentNerve.Family.splitValue`, with `splitValue_comp`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Composites of values with equal source and target are equal. -/
theorem sigma_sComp_congr {X Y Z X' Y' Z' : C} {d : SimplexCategoryᵒᵖ} {a : (sHom X Y).obj d}
    {b : (sHom Y Z).obj d} {a' : (sHom X' Y').obj d} {b' : (sHom Y' Z').obj d}
    (ha : (⟨X, Y, a⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Y', a'⟩)
    (hb : (⟨Y, Z, b⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨Y', Z', b'⟩) :
    (⟨X, Z, sComp a b⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨X', Z', sComp a' b'⟩ := by
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 ha
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj_iff.1 (eq_of_heq ha)
  obtain ⟨-, hb⟩ := Sigma.mk.inj_iff.1 hb
  obtain ⟨rfl, hb⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hb)
  rw [eq_of_heq ha, eq_of_heq hb]

namespace Chains

variable {J K : Type v} [LinearOrder J] [LinearOrder K]

/-- The vertices of the paths of a chain. -/
def support {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) : Set J :=
  {v | ∃ l, v ∈ (s.obj l).I}

/-- The first vertex is a vertex. -/
theorem left_mem_support {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    a ∈ support s :=
  ⟨0, (s.obj 0).left⟩

/-- The last vertex is a vertex. -/
theorem right_mem_support {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    b ∈ support s :=
  ⟨0, (s.obj 0).right⟩

/-- The vertices lie after the first. -/
theorem le_of_mem_support {a b v : J} {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d}
    (h : v ∈ support s) : a ≤ v :=
  let ⟨l, hl⟩ := h; (s.obj l).left_le v hl

/-- The vertices of an image are the images of the vertices. -/
theorem support_push (f : K →o J) {a b : K} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    support (push f s) = f '' support s := by
  ext v
  exact ⟨fun ⟨l, w, hw, e⟩ => ⟨w, ⟨l, hw⟩, e⟩, fun ⟨w, ⟨l, hw⟩, e⟩ => ⟨l, w, hw, e⟩⟩

/-- Restricting a chain along an operator keeps the vertices among the old ones. -/
theorem support_map {a b : J} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains a b).obj d) : support ((Chains a b).map θ s) ⊆ support s :=
  fun _ ⟨l, hl⟩ => ⟨θ.unop.toOrderHom l, hl⟩

/-- The vertices of a composite are those of the two chains. -/
theorem support_comp {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) : support (comp s t) = support s ∪ support t := by
  ext v
  exact ⟨fun ⟨l, hl⟩ => hl.imp (fun h => ⟨l, h⟩) fun h => ⟨l, h⟩,
    fun h => h.elim (fun ⟨l, hl⟩ => ⟨l, Or.inl hl⟩) fun ⟨l, hl⟩ => ⟨l, Or.inr hl⟩⟩

/-- The retraction of the vertices of a simplex onto those of a chain of paths. -/
theorem exists_retraction {r : ℕ} {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) :
    ∃ f : ⦋r⦌ ⟶ ⦋r⦌, (∀ v, vertexMap f v ∈ support s) ∧
      ∀ v ∈ support s, vertexMap f v = v := by
  classical
  let T : Fin (r + 1) → Finset (Fin (r + 1)) := fun k => Finset.univ.filter fun v =>
    (ULift.up v : ULift.{v} (Fin (r + 1))) ∈ support s ∧ v ≤ max k i.down
  have hi : ∀ k, i.down ∈ T k := fun k =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, left_mem_support s, le_max_right _ _⟩
  refine ⟨SimplexCategory.Hom.mk ⟨fun k => (T k).max' ⟨_, hi k⟩, fun a b hab => ?_⟩,
    fun v => ?_, fun v hv => ?_⟩
  · exact Finset.max'_subset _ fun w hw => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hw).2.1, (Finset.mem_filter.1 hw).2.2.trans (max_le_max hab le_rfl)⟩
  · exact (Finset.mem_filter.1 ((T v.down).max'_mem ⟨_, hi _⟩)).2.1
  · have hiv' : i ≤ v := le_of_mem_support hv
    have hiv : i.down ≤ v.down := hiv'
    refine ULift.ext _ _ (le_antisymm ?_ (Finset.le_max' _ _ ?_))
    · exact (Finset.mem_filter.1 ((T v.down).max'_mem ⟨_, hi _⟩)).2.2.trans (max_le le_rfl hiv)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hv, le_max_left _ _⟩

end Chains

variable {Q : Type (max u v)} [Category.{max u v} Q]

namespace Family

variable {A : (nerve Q).Subcomplex} {obj : Q → C} (F : Family A obj) {r : ℕ}
  (x : ComposableArrows Q r)

variable (A) in
/-- The vertices of a chain of paths in a chain span a chain in `A`. -/
def IsKnown {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    Prop :=
  ∀ (l : ℕ) (h : ⦋l⦌ ⟶ ⦋r⦌), (∀ v, vertexMap h v ∈ Chains.support s) →
    x.whiskerLeft (SimplexCategory.toCat.map h).toFunctor ∈ A.obj (op ⦋l⦌)

variable {x}

/-- A chain of paths whose vertices a map with image in `A` fixes is known. -/
theorem isKnown_of_fix {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    {s : (Chains i j).obj d} (f : ⦋r⦌ ⟶ ⦋r⦌) (hf : ∀ v ∈ Chains.support s, vertexMap f v = v)
    (hx : x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor ∈ A.obj (op ⦋r⦌)) :
    IsKnown A x s := fun l h hh => by
  have e : h ≫ f = h := by
    ext k : 3
    exact congrArg ULift.down (hf _ (hh ⟨k⟩))
  have := A.map h.op hx
  change x.whiskerLeft (SimplexCategory.toCat.map (h ≫ f)).toFunctor ∈ A.obj (op ⦋l⦌) at this
  rwa [e] at this

/-- Fewer vertices are still known. -/
theorem IsKnown.mono {i j i' j' : ULift.{v} (Fin (r + 1))} {d d' : SimplexCategoryᵒᵖ}
    {s : (Chains i j).obj d} {s' : (Chains i' j').obj d'} (hs : IsKnown A x s)
    (h : Chains.support s' ⊆ Chains.support s) : IsKnown A x s' :=
  fun l g hg => hs l g fun v => h (hg v)

/-- The vertices of an image are known exactly when those of the chain are. -/
theorem isKnown_push_iff {l : ℕ} (g : ⦋l⦌ ⟶ ⦋r⦌) {i j : ULift.{v} (Fin (l + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    IsKnown A x (Chains.push (vertexMap g) s) ↔
      IsKnown A (x.whiskerLeft (SimplexCategory.toCat.map g).toFunctor) s := by
  classical
  refine ⟨fun hs m h hh => hs m (h ≫ g) fun v => ?_, fun hs m h hh => ?_⟩
  · rw [Chains.support_push]
    exact ⟨_, hh v, rfl⟩
  · simp only [Chains.support_push] at hh
    let T : Fin (m + 1) → Finset (Fin (l + 1)) := fun k => Finset.univ.filter fun v =>
      (ULift.up v : ULift.{v} (Fin (l + 1))) ∈ Chains.support s ∧
        g.toOrderHom v = h.toOrderHom k
    have hT : ∀ k, (T k).Nonempty := fun k => by
      obtain ⟨w, hw, e⟩ := hh ⟨k⟩
      exact ⟨w.down, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw, congrArg ULift.down e⟩⟩
    have hmem : ∀ k, (ULift.up ((T k).min' (hT k)) : ULift.{v} (Fin (l + 1))) ∈ Chains.support s ∧
        g.toOrderHom ((T k).min' (hT k)) = h.toOrderHom k :=
      fun k => (Finset.mem_filter.1 ((T k).min'_mem (hT k))).2
    let σ : ⦋m⦌ ⟶ ⦋l⦌ := SimplexCategory.Hom.mk ⟨fun k => (T k).min' (hT k), fun a b hab => by
      by_contra hlt
      have hlt : (T b).min' (hT b) < (T a).min' (hT a) := lt_of_not_ge hlt
      have e : h.toOrderHom a = h.toOrderHom b := le_antisymm (h.toOrderHom.monotone hab)
        ((hmem b).2 ▸ (hmem a).2 ▸ g.toOrderHom.monotone hlt.le)
      exact absurd ((T a).min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem b).1,
        (hmem b).2.trans e.symm⟩)) (not_le.2 hlt)⟩
    have e : σ ≫ g = h := by
      ext k : 3
      exact (hmem k).2
    rw [← e]
    exact hs m σ fun v => (hmem v.down).1

/-- The values of a family at two chains that agree along a map fixing the vertices of a chain
of paths agree there. -/
theorem sigma_app_congr {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (f : ⦋r⦌ ⟶ ⦋r⦌) (hf : ∀ v ∈ Chains.support s, vertexMap f v = v)
    (y y' : A.obj (op ⦋r⦌)) (h : (A : SSet).map f.op y = (A : SSet).map f.op y') :
    (⟨_, _, F.app y i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.app y' i j d s⟩ := by
  have key : ∀ z : A.obj (op ⦋r⦌), (⟨_, _, F.app z i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.app ((A : SSet).map f.op z) i j d s⟩ := fun z =>
    (congrArg (fun p : Σ a b : ULift.{v} (Fin (r + 1)), (Chains a b).obj d =>
      (⟨_, _, F.app z p.1 p.2.1 d p.2.2⟩ : Σ X Y : C, (sHom X Y).obj d))
        (Chains.sigma_push_eq (vertexMap f) s fun k v hv => hf v ⟨k, hv⟩)).symm.trans
      (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d)) (F.app_face f z i j d s))
  rw [key y, key y', h]

variable (x)

/-- The value on a chain of paths whose vertices are known. -/
noncomputable def value {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsKnown A x s) :
    (sHom (obj (x.obj i.down)) (obj (x.obj j.down))).obj d :=
  sCast (congrArg (fun v : ULift.{v} (Fin (r + 1)) => obj (x.obj v.down))
      ((Chains.exists_retraction s).choose_spec.2 i (Chains.left_mem_support s)))
    (congrArg (fun v : ULift.{v} (Fin (r + 1)) => obj (x.obj v.down))
      ((Chains.exists_retraction s).choose_spec.2 j (Chains.right_mem_support s)))
    (F.app ⟨_, hs r _ (Chains.exists_retraction s).choose_spec.1⟩ i j d s)

variable {x}

/-- The value is computed along any map fixing the vertices. -/
theorem sigma_value {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsKnown A x s) (f : ⦋r⦌ ⟶ ⦋r⦌)
    (hf : ∀ v ∈ Chains.support s, vertexMap f v = v)
    (hx : x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor ∈ A.obj (op ⦋r⦌)) :
    (⟨_, _, F.value x s hs⟩ : Σ X Y : C, (sHom X Y).obj d) = ⟨_, _, F.app ⟨_, hx⟩ i j d s⟩ := by
  obtain ⟨g, hg, hg'⟩ := Chains.exists_retraction s
  have key : ∀ (R : ⦋r⦌ ⟶ ⦋r⦌), (∀ v, vertexMap R v ∈ Chains.support s) →
      (∀ v ∈ Chains.support s, vertexMap R v = v) →
      ∀ hR : x.whiskerLeft (SimplexCategory.toCat.map R).toFunctor ∈ A.obj (op ⦋r⦌),
        (⟨_, _, F.app ⟨_, hR⟩ i j d s⟩ : Σ X Y : C, (sHom X Y).obj d) =
          ⟨_, _, F.app ⟨_, hx⟩ i j d s⟩ := fun R _ hR' hR => by
    refine F.sigma_app_congr s g hg' ⟨_, hR⟩ ⟨_, hx⟩ (Subtype.ext ?_)
    have e : g ≫ R = g ≫ f := by
      ext k : 3
      exact congrArg ULift.down ((hR' _ (hg ⟨k⟩)).trans (hf _ (hg ⟨k⟩)).symm)
    exact congrArg (fun φ : ⦋r⦌ ⟶ ⦋r⦌ => x.whiskerLeft (SimplexCategory.toCat.map φ).toFunctor) e
  exact (mk_sCast _ _ _).trans (key _ (Chains.exists_retraction s).choose_spec.1
    (Chains.exists_retraction s).choose_spec.2 _)

/-- The value at a chain in `A` is that of the family. -/
theorem value_of_mem {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsKnown A x s) (hx : x ∈ A.obj (op ⦋r⦌)) :
    F.value x s hs = F.app ⟨x, hx⟩ i j d s := by
  have h := F.sigma_value s hs (𝟙 _) (fun _ _ => rfl) hx
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)).2

/-- Values commute with the simplicial operators. -/
theorem value_map {i j : ULift.{v} (Fin (r + 1))} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains i j).obj d) (hs : IsKnown A x s) :
    F.value x ((Chains i j).map θ s) (hs.mono (Chains.support_map θ s)) =
      (sHom _ _).map θ (F.value x s hs) := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction s
  have h₁ := F.sigma_value ((Chains i j).map θ s) (hs.mono (Chains.support_map θ s)) f
    (fun v hv => hf' v (Chains.support_map θ s hv)) (hs r f hf)
  have h₂ := F.sigma_value s hs f hf' (hs r f hf)
  rw [F.app_map] at h₁
  have h₃ := congrArg (fun p : Σ X Y : C, (sHom X Y).obj d =>
    (⟨p.1, p.2.1, (sHom p.1 p.2.1).map θ p.2.2⟩ : Σ X Y : C, (sHom X Y).obj d')) h₂
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (h₁.trans h₃.symm)).2)).2

/-- The value on a composite is the composite of the values. -/
theorem value_comp {i c j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i c).obj d) (t : (Chains c j).obj d) (h : IsKnown A x (Chains.comp s t))
    (hs : IsKnown A x s) (ht : IsKnown A x t) :
    F.value x (Chains.comp s t) h = sComp (F.value x s hs) (F.value x t ht) := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction (Chains.comp s t)
  rw [Chains.support_comp] at hf'
  have hx := h r f hf
  have h₀ := F.sigma_value (Chains.comp s t) h f (fun v hv => hf' v (Chains.support_comp s t ▸ hv)) hx
  rw [F.app_comp] at h₀
  have h₁ := sigma_sComp_congr (F.sigma_value s hs f (fun v hv => hf' v (Or.inl hv)) hx)
    (F.sigma_value t ht f (fun v hv => hf' v (Or.inr hv)) hx)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 (h₀.trans h₁.symm)).2)).2

/-- The value on an image is the value in the pulled back chain. -/
theorem value_push {l : ℕ} (g : ⦋l⦌ ⟶ ⦋r⦌) {i j : ULift.{v} (Fin (l + 1))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d)
    (h : IsKnown A x (Chains.push (vertexMap g) s)) :
    (⟨_, _, F.value x _ h⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨_, _, F.value _ s ((isKnown_push_iff g s).1 h)⟩ := by
  obtain ⟨f, hf, hf'⟩ := Chains.exists_retraction (Chains.push (vertexMap g) s)
  obtain ⟨e, he, he'⟩ := Chains.exists_retraction s
  have hk := (isKnown_push_iff g s).1 h
  refine (F.sigma_value _ h f hf' (h r f hf)).trans (Eq.trans ?_
    (F.sigma_value s hk e he' (hk l e he)).symm)
  refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
    (F.app_face g ⟨_, h r f hf⟩ i j d s)).trans (F.sigma_app_congr s e he'
      ((A : SSet).map g.op ⟨_, h r f hf⟩) ⟨_, hk l e he⟩ (Subtype.ext ?_))
  change x.whiskerLeft (SimplexCategory.toCat.map (e ≫ g ≫ f)).toFunctor =
    x.whiskerLeft (SimplexCategory.toCat.map (e ≫ e ≫ g)).toFunctor
  refine congrArg (fun φ : ⦋l⦌ ⟶ ⦋r⦌ => x.whiskerLeft (SimplexCategory.toCat.map φ).toFunctor) ?_
  ext k : 3
  refine congrArg ULift.down ((hf' _ ?_).trans (congrArg (vertexMap g) (he' _ (he ⟨k⟩)).symm))
  rw [Chains.support_push]
  exact ⟨_, he ⟨k⟩, rfl⟩

variable (A) in
/-- A chain of paths is a composite of two chains with known vertices. -/
def IsSplit (x : ComposableArrows Q r) {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) : Prop :=
  ∃ (e : ULift.{v} (Fin (r + 1))) (s₁ : (Chains i e).obj d) (s₂ : (Chains e j).obj d),
    Chains.comp s₁ s₂ = s ∧ IsKnown A x s₁ ∧ IsKnown A x s₂

variable (x) in
/-- The composite of the values on the two parts. -/
noncomputable def splitValue {i j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (hs : IsSplit A x s) :
    (sHom (obj (x.obj i.down)) (obj (x.obj j.down))).obj d :=
  sComp (F.value x _ hs.choose_spec.choose_spec.choose_spec.2.1)
    (F.value x _ hs.choose_spec.choose_spec.choose_spec.2.2)

/-- The composite of the values does not depend on the cut. -/
theorem sComp_value_eq {i e e' j : ULift.{v} (Fin (r + 1))} (hee : e ≤ e') {d : SimplexCategoryᵒᵖ}
    {s₁ : (Chains i e).obj d} {s₂ : (Chains e j).obj d} {t₁ : (Chains i e').obj d}
    {t₂ : (Chains e' j).obj d} (h : Chains.comp s₁ s₂ = Chains.comp t₁ t₂)
    (hs₁ : IsKnown A x s₁) (hs₂ : IsKnown A x s₂) (ht₁ : IsKnown A x t₁) (ht₂ : IsKnown A x t₂) :
    sComp (F.value x s₁ hs₁) (F.value x s₂ hs₂) = sComp (F.value x t₁ ht₁) (F.value x t₂ ht₂) := by
  have hej : e' ≤ j := Chains.le_of_chain t₂
  have hie : i ≤ e := Chains.le_of_chain s₁
  have hs₂' : s₂ ∈ (Chains.through e' e j).obj d := fun l => by
    have hmem : e' ∈ (s₁.obj l).I ∪ (s₂.obj l).I := by
      have := congrArg (fun z : (Chains i j).obj d => (z.obj l).I) h
      simp only [Chains.comp_obj] at this
      rw [this]
      exact Or.inr (t₂.obj l).left
    refine hmem.elim (fun h' => ?_) _root_.id
    obtain rfl : e = e' := le_antisymm hee ((s₁.obj l).le_right _ h')
    exact (s₂.obj l).left
  obtain ⟨m, w, rfl⟩ : ∃ (m : (Chains e e').obj d) (w : (Chains e' j).obj d),
      Chains.comp m w = s₂ :=
    ⟨_, _, Chains.comp_cutLeft_cutRight hee hej s₂ hs₂'⟩
  rw [← Chains.comp_assoc] at h
  obtain rfl : w = t₂ := by
    have := congrArg (Chains.cutRight e' hej) h
    rwa [Chains.cutRight_comp, Chains.cutRight_comp] at this
  obtain rfl : Chains.comp s₁ m = t₁ := by
    have := congrArg (Chains.cutLeft e' (hie.trans hee)) h
    rwa [Chains.cutLeft_comp, Chains.cutLeft_comp] at this
  have hm' : IsKnown A x m := hs₂.mono (by
    rw [Chains.support_comp]; exact Set.subset_union_left)
  rw [F.value_comp m w hs₂ hm' ht₂, F.value_comp s₁ m ht₁ hs₁ hm', sComp_assoc]

/-- On a composite of two known chains the value is the composite of the values. -/
theorem splitValue_comp {i e j : ULift.{v} (Fin (r + 1))} {d : SimplexCategoryᵒᵖ}
    (s₁ : (Chains i e).obj d) (s₂ : (Chains e j).obj d) (h₁ : IsKnown A x s₁)
    (h₂ : IsKnown A x s₂) (hs : IsSplit A x (Chains.comp s₁ s₂)) :
    F.splitValue x _ hs = sComp (F.value x s₁ h₁) (F.value x s₂ h₂) := by
  have h := hs.choose_spec.choose_spec.choose_spec
  rcases le_total hs.choose e with he | he
  · exact F.sComp_value_eq he h.1 _ _ _ _
  · exact (F.sComp_value_eq he h.1.symm _ _ _ _).symm

/-- Split values commute with the simplicial operators. -/
theorem splitValue_map {i j : ULift.{v} (Fin (r + 1))} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (s : (Chains i j).obj d) (hs : IsSplit A x s) (hs' : IsSplit A x ((Chains i j).map θ s)) :
    F.splitValue x _ hs' = (sHom _ _).map θ (F.splitValue x s hs) := by
  obtain ⟨e, s₁, s₂, rfl, h₁, h₂⟩ := hs
  have e' : (Chains i j).map θ (Chains.comp s₁ s₂) =
      Chains.comp ((Chains i e).map θ s₁) ((Chains e j).map θ s₂) := rfl
  revert hs'
  rw [e']
  intro hs'
  refine (F.splitValue_comp _ _ (h₁.mono (Chains.support_map θ s₁))
    (h₂.mono (Chains.support_map θ s₂)) hs').trans ?_
  refine Eq.trans ?_ (congrArg ((sHom _ _).map θ) (F.splitValue_comp s₁ s₂ h₁ h₂ _)).symm
  rw [F.value_map θ s₁ h₁, F.value_map θ s₂ h₂, sComp_map]

end Family

end CoherentNerve
