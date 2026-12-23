/-
The homology of a homotopy pushout.
-/
import Canon.Lemmas.FurtherNotions.HomotopyColimit.Acyclic
import Canon.Lemmas.StatementNotions.HomotopyColimit.Cocycle

/-!
# The homology of a homotopy pushout

Let `N₁` and `N₂` be submodules of `V`.  The homotopy colimit of `V ⧸ N₁ ← V → V ⧸ N₂`, with these
modules in degree zero, has first homology `N₁ ⊓ N₂`.

## Main definitions

* `FurtherNotions.HomotopyColimit.quotients N₁ N₂`: the diagram.

## Main results

* `FurtherNotions.HomotopyColimit.nonempty_homology_one`.
-/

open CategoryTheory Limits ChainFactorization ChainFactorization.hocolim FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherNotions.HomotopyColimit

section Vertices

variable {P : Type} [Preorder P] {K : Type w} [CommRing K]
  (F : P ⥤ ChainComplex (ModuleCat.{w} K) ℕ)

/-- The component at an index of a chain of degree zero. -/
def atVertex (x : P) : (hocolim F).X 0 ⟶ (F.obj x).X 0 :=
  rowComponent (bicomplex F) 0 0 0 ≫ component 0 0 (point x)

theorem atVertex_self (x : P) (v : (F.obj x).X 0) :
    (atVertex F x).hom ((ι₀ F x 0).hom v) = v :=
  (congrArg (component 0 0 (point x)).hom (rowComponent_self (bicomplex F) (n := 0) rfl _)).trans
    (component_incl_self (point x) v)

theorem atVertex_of_ne {x y : P} (h : y ≠ x) (v : (F.obj y).X 0) :
    (atVertex F x).hom ((ι₀ F y 0).hom v) = 0 :=
  (congrArg (component 0 0 (point x)).hom (rowComponent_self (bicomplex F) (n := 0) rfl _)).trans
    (component_incl_of_ne (σ := point x) (τ := point y)
      (fun e => h (congrArg (fun σ : Fin 1 →o P => σ 0) e)) v)

/-- A repeated index gives a boundary. -/
theorem ι₁_refl (x : P) : ι₁ F (le_refl x) =
    hocolim.ι F (triple (le_refl x) (le_refl x)) 0 rfl ≫ (hocolim F).d 2 1 := by
  have e : (F.map (homOfLE (le_refl x))).f 0 = 𝟙 _ := congr(($(F.map_id x)).f 0)
  rw [ι_triple_d_zero, e, Category.id_comp, sub_self, zero_add]

end Vertices

/-- The shape `(true, false) ← (false, false) → (false, true)` of a pushout. -/
abbrev Corner : Type := {p : Bool × Bool // p ≠ (true, true)}

variable {K : Type w} [CommRing K] {V : Type w} [AddCommGroup V] [Module K V]
  (N₁ N₂ : Submodule K V)

/-- The submodules `0`, `N₁` and `N₂`. -/
def cornerSubmodule (p : Corner) : Submodule K V :=
  (if p.1.1 then N₁ else ⊥) ⊔ if p.1.2 then N₂ else ⊥

theorem cornerSubmodule_mono {p q : Corner} (h : p ≤ q) :
    cornerSubmodule N₁ N₂ p ≤ cornerSubmodule N₁ N₂ q := by
  have h1 : p.1.1 ≤ q.1.1 := h.1
  have h2 : p.1.2 ≤ q.1.2 := h.2
  refine sup_le_sup ?_ ?_
  · split_ifs with hp hq
    · exact le_rfl
    · exact absurd (h1 hp) hq
    · exact bot_le
    · exact bot_le
  · split_ifs with hp hq
    · exact le_rfl
    · exact absurd (h2 hp) hq
    · exact bot_le
    · exact bot_le

/-- The diagram `V ⧸ N₁ ← V → V ⧸ N₂`. -/
def quotients : Corner ⥤ ModuleCat.{w} K where
  obj p := .of K (V ⧸ cornerSubmodule N₁ N₂ p)
  map h := ModuleCat.ofHom (Submodule.factor (cornerSubmodule_mono N₁ N₂ (leOfHom h)))
  map_id p := ModuleCat.hom_ext (Submodule.linearMap_qext _ (Submodule.factor_comp_mk
    (cornerSubmodule_mono N₁ N₂ (le_refl p))))
  map_comp f g := ModuleCat.hom_ext (Submodule.factor_comp
    (cornerSubmodule_mono N₁ N₂ (leOfHom f)) (cornerSubmodule_mono N₁ N₂ (leOfHom g))).symm

/-- The diagram, with the modules in degree zero. -/
abbrev pushout : Corner ⥤ ChainComplex (ModuleCat.{w} K) ℕ :=
  quotients N₁ N₂ ⋙ ChainComplex.single₀ _

/-- The map of the quotients over `false` to `V`. -/
def fromApex {x y : Corner} (h : x ≤ y) : (quotients N₁ N₂).obj x ⟶ ModuleCat.of K V :=
  if c : x.1.1 = false ∧ y.1.1 = true then
    ModuleCat.ofHom ((cornerSubmodule N₁ N₂ x).liftQ LinearMap.id (by
      have hy : y.1.2 = false := by
        obtain ⟨⟨a, b⟩, hy⟩ := y
        obtain rfl : a = true := c.2
        simpa using hy
      have hx : x.1.2 = false := le_bot_iff.1 (h.2.trans hy.le)
      simp [cornerSubmodule, c.1, hx]))
  else 0

omit N₁ N₂ in
theorem liftQ_factor {N N' : Submodule K V} (h : N ≤ N') (hN : N ≤ LinearMap.ker LinearMap.id)
    (hN' : N' ≤ LinearMap.ker LinearMap.id) :
    N.liftQ LinearMap.id hN = N'.liftQ LinearMap.id hN' ∘ₗ Submodule.factor h := by
  ext v
  rfl

theorem fromApex_additive {x y z : Corner} (h : x ≤ y) (h' : y ≤ z) :
    fromApex N₁ N₂ (h.trans h') =
      fromApex N₁ N₂ h + (quotients N₁ N₂).map (homOfLE h) ≫ fromApex N₁ N₂ h' := by
  have h1 : x.1.1 ≤ y.1.1 := h.1
  have h1' : y.1.1 ≤ z.1.1 := h'.1
  rcases hx : x.1.1 with - | - <;> rcases hy : y.1.1 with - | - <;> rcases hz : z.1.1 with - | -
  all_goals simp only [hx, hy, hz] at h1 h1'
  all_goals first | exact absurd h1 (by decide) | exact absurd h1' (by decide) | skip
  all_goals simp [fromApex, hx, hy, hz]
  · exact ModuleCat.hom_ext (liftQ_factor (cornerSubmodule_mono N₁ N₂ h) _ _)
  · exact (add_zero _).symm

/-- The apex `(false, false)`. -/
abbrev apex : Corner := ⟨(false, false), by decide⟩

/-- The corner `(true, false)`. -/
abbrev left : Corner := ⟨(true, false), by decide⟩

/-- The corner `(false, true)`. -/
abbrev right : Corner := ⟨(false, true), by decide⟩

theorem apex_le (x : Corner) : apex ≤ x := ⟨Bool.false_le _, Bool.false_le _⟩

theorem eq_of_lt {x y : Corner} (h : x ≤ y) (hxy : x ≠ y) : x = apex ∧ (y = left ∨ y = right) := by
  revert x y
  decide

/-- The class of a vector at an index. -/
def classAt (x : Corner) : V →ₗ[K] ((pushout N₁ N₂).obj x).X 0 := (cornerSubmodule N₁ N₂ x).mkQ

/-- A vector at the apex, along the arrow to another corner. -/
def edge (x : Corner) : V →ₗ[K] (hocolim (pushout N₁ N₂)).X 1 :=
  (ι₁ (pushout N₁ N₂) (apex_le x)).hom ∘ₗ classAt N₁ N₂ apex

/-- A vector at a corner. -/
def vertex (x : Corner) : V →ₗ[K] (hocolim (pushout N₁ N₂)).X 0 :=
  (ι₀ (pushout N₁ N₂) x 0).hom ∘ₗ classAt N₁ N₂ x

theorem map_classAt {x y : Corner} (h : x ≤ y) (v : V) :
    (((pushout N₁ N₂).map (homOfLE h)).f 0).hom (classAt N₁ N₂ x v) = classAt N₁ N₂ y v :=
  congr(ModuleCat.Hom.hom $(ChainComplex.single₀_map_f_zero ((quotients N₁ N₂).map (homOfLE h)))
    (classAt N₁ N₂ x v))

theorem d_edge (x : Corner) (v : V) :
    ((hocolim (pushout N₁ N₂)).d 1 0).hom (edge N₁ N₂ x v) =
      vertex N₁ N₂ x v - vertex N₁ N₂ apex v :=
  (congr(ModuleCat.Hom.hom $(ι_pair_d_zero (pushout N₁ N₂) (apex_le x))
    (classAt N₁ N₂ apex v))).trans (congrArg (fun a => (ι₀ (pushout N₁ N₂) x 0).hom a - _)
      (map_classAt N₁ N₂ (apex_le x) v))

theorem atVertex_vertex (x : Corner) (v : V) :
    (atVertex (pushout N₁ N₂) x).hom (vertex N₁ N₂ x v) = classAt N₁ N₂ x v :=
  atVertex_self _ _ _

theorem atVertex_vertex_of_ne {x y : Corner} (h : y ≠ x) (v : V) :
    (atVertex (pushout N₁ N₂) x).hom (vertex N₁ N₂ y v) = 0 :=
  atVertex_of_ne _ h _

omit N₁ N₂ in
theorem eq_zero_of_sum {A : Type*} [AddCommGroup A] [Module K A] (f : V →ₗ[K] A) {a b c : V}
    (h : a + b + c = 0) : (f b = 0 → f c = 0 → f a = 0) ∧ (f a = 0 → f c = 0 → f b = 0) ∧
      (f a = 0 → f b = 0 → f c = 0) := by
  have h' := congrArg f h
  rw [map_add, map_add, map_zero] at h'
  refine ⟨?_, ?_, ?_⟩ <;> intro h1 h2 <;> rw [h1, h2] at h' <;> simpa using h'

/-- The two quotients and the apex are independent in degree zero. -/
theorem vertex_eq_zero {u v w : V}
    (h : vertex N₁ N₂ left u + vertex N₁ N₂ right v + vertex N₁ N₂ apex w = 0) :
    u ∈ N₁ ∧ v ∈ N₂ ∧ w = 0 := by
  have key (x : Corner) := eq_zero_of_sum (atVertex (pushout N₁ N₂) x).hom h
  have h0 {x : Corner} {v : V} {S : Submodule K V} (hS : cornerSubmodule N₁ N₂ x = S)
      (h : (atVertex (pushout N₁ N₂) x).hom (vertex N₁ N₂ x v) = 0) : v ∈ S :=
    hS ▸ (Submodule.Quotient.mk_eq_zero _).1 ((atVertex_vertex N₁ N₂ x v).symm.trans h)
  have h1 {x y : Corner} (h : y ≠ x) (v : V) := atVertex_vertex_of_ne N₁ N₂ h v
  have e1 : cornerSubmodule N₁ N₂ left = N₁ := sup_bot_eq N₁
  have e2 : cornerSubmodule N₁ N₂ right = N₂ := bot_sup_eq N₂
  have e3 : cornerSubmodule N₁ N₂ apex = ⊥ := sup_bot_eq ⊥
  have k1 := (key left).1 (h1 (by decide) v) (h1 (by decide) w)
  have k2 := (key right).2.1 (h1 (by decide) u) (h1 (by decide) w)
  have k3 := (key apex).2.2 (h1 (by decide) u) (h1 (by decide) v)
  exact ⟨h0 e1 k1, h0 e2 k2, (Submodule.mem_bot K).1 (h0 e3 k3)⟩

/-- Every chain of degree one is a sum of two edges, up to a boundary. -/
theorem exists_edges (z : (hocolim (pushout N₁ N₂)).X 1) :
    ∃ u v y, edge N₁ N₂ left u + edge N₁ N₂ right v +
      ((hocolim (pushout N₁ N₂)).d 2 1).hom y = z := by
  let S : Submodule K ((hocolim (pushout N₁ N₂)).X 1) :=
    (LinearMap.range (edge N₁ N₂ left) ⊔ LinearMap.range (edge N₁ N₂ right)) ⊔
      LinearMap.range ((hocolim (pushout N₁ N₂)).d 2 1).hom
  have hS : ModuleCat.ofHom S.mkQ = 0 := by
    refine HomologicalComplex₂.total.hom_ext _ fun q m hn => sequenceTerm_hom_ext q fun σ => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun v => (Submodule.Quotient.mk_eq_zero S).2 ?_)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : q = 0 ∧ m = 1 ∨ q = 1 ∧ m = 0 := by
      have : q + m = 1 := hn
      omega
    · obtain ⟨x, y, h, rfl⟩ : ∃ x y, ∃ h : x ≤ y, σ = hocolim.pair h :=
        ⟨_, _, σ.monotone (by decide : (0 : Fin 2) ≤ 1),
          OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)⟩
      change (ι₁ (pushout N₁ N₂) h).hom v ∈ S
      obtain rfl | hxy := eq_or_ne x y
      · rw [ι₁_refl]
        exact Submodule.mem_sup_right ⟨_, rfl⟩
      · obtain ⟨rfl, rfl | rfl⟩ := eq_of_lt h hxy <;>
          obtain ⟨v, rfl⟩ : ∃ v', classAt N₁ N₂ apex v' = v := Submodule.mkQ_surjective _ v
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left ⟨v, rfl⟩)
        · exact Submodule.mem_sup_left (Submodule.mem_sup_right ⟨v, rfl⟩)
    · have hv : v = 0 := congr($((HomologicalComplex.isZero_single_obj_X _ _ _ _
        one_ne_zero : IsZero (((pushout N₁ N₂).obj (σ 0)).X 1)).eq_of_src (𝟙 _) 0) v)
      change (hocolim.ι (pushout N₁ N₂) σ 1 hn).hom v ∈ S
      rw [hv, map_zero]
      exact S.zero_mem
  have hz : z ∈ S := (Submodule.Quotient.mk_eq_zero S).1 congr($hS z)
  obtain ⟨a, ha, b, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩ := Submodule.mem_sup.1 ha
  exact ⟨u, v, y, rfl⟩

theorem edge_independent {u v : V} {y : (hocolim (pushout N₁ N₂)).X 2}
    (h : edge N₁ N₂ left u + edge N₁ N₂ right v = ((hocolim (pushout N₁ N₂)).d 2 1).hom y) :
    u = 0 := by
  obtain ⟨Φ, hd, hΦ⟩ := exists_cocycle (pushout N₁ N₂) (T := (ChainComplex.single₀ _).obj (.of K V))
    (fun h => (ChainComplex.single₀ _).map (fromApex N₁ N₂ h))
    (fun h h' => by
      rw [fromApex_additive N₁ N₂ h h', Functor.map_add, Functor.map_comp]
      rfl) rfl
  have h1 (x : Corner) (v : V) : Φ.hom (edge N₁ N₂ x v) =
      (fromApex N₁ N₂ (apex_le x)).hom (Submodule.Quotient.mk v) :=
    (congr(ModuleCat.Hom.hom $(hΦ (apex_le x)) (classAt N₁ N₂ apex v))).trans
      (congr(ModuleCat.Hom.hom $(ChainComplex.single₀_map_f_zero (fromApex N₁ N₂ (apex_le x)))
        (classAt N₁ N₂ apex v)))
  have h2 : Φ.hom (edge N₁ N₂ left u + edge N₁ N₂ right v) = 0 :=
    (congrArg Φ.hom h).trans congr(ModuleCat.Hom.hom $hd y)
  have h3 : fromApex N₁ N₂ (apex_le right) = 0 := dif_neg (by decide)
  have h4 : fromApex N₁ N₂ (apex_le left) = ModuleCat.ofHom ((cornerSubmodule N₁ N₂ apex).liftQ
    LinearMap.id (by simp [cornerSubmodule])) := dif_pos (by decide)
  rw [map_add, h1, h1, h3, h4] at h2
  exact (add_zero u).symm.trans h2

theorem vertex_of_mem {x : Corner} {v : V} (h : v ∈ cornerSubmodule N₁ N₂ x) :
    vertex N₁ N₂ x v = 0 :=
  (congrArg (ι₀ (pushout N₁ N₂) x 0).hom ((Submodule.Quotient.mk_eq_zero _).2 h)).trans
    (map_zero _)

theorem d_edges (u v : V) :
    ((hocolim (pushout N₁ N₂)).d 1 0).hom (edge N₁ N₂ left u + edge N₁ N₂ right v) =
      vertex N₁ N₂ left u + vertex N₁ N₂ right v + vertex N₁ N₂ apex (-(u + v)) := by
  rw [map_add, d_edge, d_edge, map_neg, map_add]
  abel

/-- The first homology of the homotopy colimit of `V ⧸ N₁ ← V → V ⧸ N₂` is `N₁ ⊓ N₂`. -/
theorem nonempty_homology_one :
    Nonempty ((hocolim (pushout N₁ N₂)).homology 1 ≃ₗ[K] ↥(N₁ ⊓ N₂)) := by
  let S := (hocolim (pushout N₁ N₂)).sc' 2 1 0
  have e1 : cornerSubmodule N₁ N₂ left = N₁ := sup_bot_eq N₁
  have e2 : cornerSubmodule N₁ N₂ right = N₂ := bot_sup_eq N₂
  let f : ↥(N₁ ⊓ N₂) →ₗ[K] LinearMap.ker S.g.hom :=
    ((edge N₁ N₂ left - edge N₁ N₂ right) ∘ₗ (N₁ ⊓ N₂).subtype).codRestrict _ fun v => by
      have h := d_edges N₁ N₂ v (-v)
      rw [map_neg, ← sub_eq_add_neg] at h
      refine h.trans ?_
      rw [vertex_of_mem N₁ N₂ (e1.symm ▸ v.2.1), vertex_of_mem N₁ N₂ (e2.symm ▸ neg_mem v.2.2),
        add_neg_cancel, neg_zero, map_zero, add_zero, add_zero]
      rfl
  let e : ↥(N₁ ⊓ N₂) →ₗ[K] LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles :=
    (LinearMap.range S.moduleCatToCycles).mkQ ∘ₗ f
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).2 fun v hv => ?_, fun z => ?_⟩
    · obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 hv
      refine Subtype.ext (edge_independent N₁ N₂ (v := -v) (y := y) ?_)
      rw [map_neg, ← sub_eq_add_neg]
      exact (congrArg Subtype.val hy).symm
    · obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨u, v, y, rfl⟩ := exists_edges N₁ N₂ z
      obtain ⟨hu, hv, huv⟩ := vertex_eq_zero N₁ N₂ ((d_edges N₁ N₂ u v).symm.trans
        (((add_zero _).symm.trans (congrArg (_ + ·) (S.moduleCat_zero_apply y).symm)).trans
          ((map_add S.g.hom _ _).symm.trans hz)))
      obtain rfl : v = -u := (neg_eq_of_add_eq_zero_right (neg_eq_zero.1 huv)).symm
      refine ⟨⟨u, hu, neg_mem_iff.1 hv⟩, (Submodule.Quotient.eq _).2 ⟨-y, Subtype.ext ?_⟩⟩
      have h (a b c : (hocolim (pushout N₁ N₂)).X 1) : -c = a - b - (a + -b + c) := by abel
      refine (map_neg S.f.hom y).trans
        ((h (edge N₁ N₂ left u) (edge N₁ N₂ right u) (S.f.hom y)).trans ?_)
      rw [← map_neg]
      rfl
  exact ⟨((hocolim (pushout N₁ N₂)).homologyIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv ≪≫ₗ (LinearEquiv.ofBijective e he).symm⟩

end FurtherNotions.HomotopyColimit

end
