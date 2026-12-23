/-
The isomorphisms of graphs of groups in the proofs are the official ones.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Basic
import Canon.Lemmas.Links3.BassSerre.IsoRealisation
import Canon.Lemmas.Links3.Proofs.GroupTheory.GraphGroups

/-!
# Isomorphisms of graphs of groups

An isomorphism of graphs of groups in the proofs consists of a bijection of the vertices and one of
the darts, of isomorphisms of the vertex groups and of a conjugating element for each dart.  The
official isomorphisms consist of the same data and of isomorphisms of the edge groups, which are
determined by the rest.

## Main definitions and results

* `Published3.Links.GraphGroups.isoEquiv`: the two kinds of isomorphisms correspond.
* `Published3.Links.GraphGroups.isoEquiv_apply`: corresponding isomorphisms have the same data.
-/

noncomputable section

namespace Published3.Links.GraphGroups

open LowDimensionalTopology Published3.BassSerre

variable {K K' : Type} [Group K] [Group K'] {V V' D D' : Type} {Γ : GraphGroup K V D}
  {Γ' : GraphGroup K' V' D'} {O : Set D} {O' : Set D'} (hO : IsOrientation Γ O)
  (hO' : IsOrientation Γ' O')

/-- The value in the ambient group of an element of a vertex group. -/
def value (p : Σ v, (graph hO).vertexGroup v) : K :=
  (p.2 : Γ.grp p.1)

/-- An element of a vertex group is determined by the vertex and the value. -/
theorem value_ext {p q : Σ v, (graph hO).vertexGroup v} (h : p.1 = q.1)
    (h' : value hO p = value hO q) : p = q := by
  obtain ⟨v, g⟩ := p
  obtain ⟨w, k⟩ := q
  obtain rfl : v = w := h
  exact congrArg _ (Subtype.ext h')

/-- The image of an element of an edge group at the start of an edge with a direction. -/
def edgeImage (x : O × Bool) (c : (graph hO).edgeGroup x.1) : Σ v, (graph hO).vertexGroup v :=
  ⟨_, edgeHom x c⟩

/-- The homomorphisms from the edge groups to the vertex groups are injective. -/
theorem value_edgeImage_injective (x : O × Bool) :
    Function.Injective fun c => value hO (edgeImage hO x c) := by
  obtain ⟨e, _ | _⟩ := x
  · exact Subtype.val_injective.comp ((graph hO).ω_injective e)
  · exact Subtype.val_injective

/-- The gluing along a dart takes one image of an element of the edge group to the other one. -/
theorem tr_value (x : O × Bool) (c : (graph hO).edgeGroup x.1) :
    Γ.tr (dart Γ x) (value hO (edgeImage hO x c)) = value hO (edgeImage hO (x.1, !x.2) c) := by
  obtain ⟨e, _ | _⟩ := x
  · exact Γ.tr_rev e c c.2
  · rfl

/-- The subgroup of a dart consists of the images of the elements of the edge group. -/
theorem mem_edge_iff (x : O × Bool) {a : K} :
    a ∈ Γ.edge (dart Γ x) ↔ ∃ c, value hO (edgeImage hO x c) = a := by
  refine ⟨fun ha => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := (mem_range_edgeHom hO x ⟨a, (mem_grp_source hO x).2 (Γ.edge_le _ ha)⟩).2 ha
    exact ⟨c, congrArg Subtype.val hc⟩
  · rintro ⟨c, rfl⟩
    exact (mem_range_edgeHom hO x _).1 ⟨c, rfl⟩

include hO in
/-- The opposite dart belongs to the edge run backwards. -/
theorem rev_dart (x : O × Bool) : Γ.rev (dart Γ x) = dart Γ (x.1, !x.2) :=
  ((dart_eq_rev_iff hO).2 rfl).symm

section OfIso

variable {hO hO'} (J : BassSerre.Iso (graph hO) (graph hO'))

/-- The bijection of the edges with a direction. -/
def edgeEquiv : O × Bool ≃ O' × Bool :=
  .prodShear J.edge fun e => Function.Involutive.toPerm (· == J.isOriented e) fun b => by
    cases b <;> cases J.isOriented e <;> rfl

/-- An edge run backwards goes to the image run backwards. -/
theorem edgeEquiv_not (x : O × Bool) :
    edgeEquiv J (x.1, !x.2) = ((edgeEquiv J x).1, !(edgeEquiv J x).2) := by
  obtain ⟨e, b⟩ := x
  refine Prod.ext rfl ?_
  show ((!b) == J.isOriented e) = !(b == J.isOriented e)
  cases b <;> cases J.isOriented e <;> rfl

/-- The value of the image of an element of a vertex group. -/
def imageValue (p : Σ v, (graph hO).vertexGroup v) : K' :=
  value hO' ⟨_, J.vertexIso p.1 p.2⟩

/-- The value of the image determines the element of a vertex group. -/
theorem imageValue_injOn {p q : Σ v, (graph hO).vertexGroup v} (h : p.1 = q.1)
    (h' : imageValue J p = imageValue J q) : p = q := by
  obtain ⟨v, g⟩ := p
  obtain ⟨w, k⟩ := q
  obtain rfl : v = w := h
  exact congrArg _ ((J.vertexIso v).injective (Subtype.ext h'))

/-- The value of the conjugating element. -/
def conjValue (x : O × Bool) : K' :=
  value hO' ⟨_, J.δ x⟩

/-- The image of an element of an edge group. -/
theorem imageValue_edgeImage (x : O × Bool) (c : (graph hO).edgeGroup x.1) :
    imageValue J (edgeImage hO x c) = conjValue J x *
      value hO' (edgeImage hO' (edgeEquiv J x) (J.edgeIso x.1 c)) * (conjValue J x)⁻¹ :=
  congrArg (value hO') (J.map_edgeHom x c)

/-- The gluing along the image of a dart. -/
theorem tr_edgeEquiv (x : O × Bool) (c : (graph hO).edgeGroup x.1) :
    Γ'.tr (dart Γ' (edgeEquiv J x))
      (value hO' (edgeImage hO' (edgeEquiv J x) (J.edgeIso x.1 c))) =
        value hO' (edgeImage hO' (edgeEquiv J (x.1, !x.2)) (J.edgeIso x.1 c)) :=
  (tr_value hO' _ _).trans (congrArg
    (fun b => value hO' (edgeImage hO' (J.edge x.1, b) (J.edgeIso x.1 c)))
    (congrArg Prod.snd (edgeEquiv_not J x).symm))

/-- The isomorphism of the proofs that belongs to an official one. -/
def ofIso : GraphGroup.Iso Γ Γ' where
  vertexEquiv := J.vertex
  dartEquiv := (dartEquiv hO).symm.trans ((edgeEquiv J).trans (dartEquiv hO'))
  src_eq d := by
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    rw [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (src_dart hO' (J.dart x)).trans
      ((J.source_dart x).trans (congrArg J.vertex (src_dart hO x).symm))
  rev_eq d := by
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    rw [show Γ.rev (dartEquiv hO x) = dartEquiv hO _ from rev_dart hO x]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, edgeEquiv_not]
    exact rev_dart hO' _
  grpEquiv := J.vertexIso
  conj d := conjValue J ((dartEquiv hO).symm d)
  conj_mem d := by
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    rw [Equiv.symm_apply_apply, show Γ.src (dartEquiv hO x) = _ from src_dart hO x,
      ← J.source_dart]
    exact (J.δ x : Γ'.grp _).2
  edge_iff d a := by
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    rw [Equiv.symm_apply_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    refine (mem_edge_iff hO x).trans (.trans ?_ (mem_edge_iff hO' _).symm)
    have ha : (J.vertexIso _ a : Γ'.grp _) = imageValue J ⟨_, a⟩ := rfl
    have hx := (src_dart hO x).symm
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨J.edgeIso _ c, ?_⟩
      rw [ha, ← value_ext hO (q := ⟨_, a⟩) hx hc, imageValue_edgeImage]
      group
    · rintro ⟨c, hc⟩
      obtain ⟨c, rfl⟩ := (J.edgeIso x.1).surjective c
      refine ⟨c, congrArg (value hO) (imageValue_injOn J (q := ⟨_, a⟩) hx ?_)⟩
      rw [imageValue_edgeImage, hc, ha]
      group
  tr_eq d a ha := by
    obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    obtain ⟨c, rfl⟩ := (mem_edge_iff hO x).1 ha
    have h1 : (J.vertexIso _ (⟨_, Γ.edge_le _ ha⟩ : Γ.grp _) : Γ'.grp _) =
        imageValue J (edgeImage hO x c) :=
      congrArg (imageValue J) (value_ext hO (p := ⟨_, (⟨_, Γ.edge_le _ ha⟩ : Γ.grp _)⟩)
        (q := edgeImage hO x c) (src_dart hO x) rfl)
    have h2 : (J.vertexIso _ (⟨_, Γ.tr_mem_grp ha⟩ : Γ.grp _) : Γ'.grp _) =
        imageValue J (edgeImage hO (x.1, !x.2) c) :=
      congrArg (imageValue J) (value_ext hO (p := ⟨_, (⟨_, Γ.tr_mem_grp ha⟩ : Γ.grp _)⟩)
        (q := edgeImage hO (x.1, !x.2) c)
        ((tgt_dart hO x).trans (Iso.source_not (Γ' := graph hO) x).symm) (tr_value hO x c))
    refine h2.trans ?_
    rw [show Γ.rev (dartEquiv hO x) = dartEquiv hO _ from rev_dart hO x, h1]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [imageValue_edgeImage J x, imageValue_edgeImage J (x.1, !x.2)]
    refine congrArg (_ * · * _) ((tr_edgeEquiv J x c).symm.trans (congrArg _ ?_))
    group

/-- The images of the darts. -/
theorem ofIso_dartEquiv (x : O × Bool) :
    (ofIso J).dartEquiv (dart Γ x) = dart Γ' (edgeEquiv J x) :=
  congrArg (fun y => dart Γ' (edgeEquiv J y)) ((dartEquiv hO).symm_apply_apply x)

/-- The conjugating elements. -/
theorem ofIso_conj (x : O × Bool) : (ofIso J).conj (dart Γ x) = conjValue J x :=
  congrArg (conjValue J) ((dartEquiv hO).symm_apply_apply x)

/-- An official isomorphism is determined by the bijections and the values. -/
theorem iso_ext {J J' : BassSerre.Iso (graph hO) (graph hO')} (hv : J.vertex = J'.vertex)
    (he : ∀ x, edgeEquiv J x = edgeEquiv J' x) (hg : ∀ p, imageValue J p = imageValue J' p)
    (hδ : ∀ x, conjValue J x = conjValue J' x) : J = J' := by
  obtain ⟨v, e, o, vi, ei, δ, h⟩ := J
  obtain ⟨v', e', o', vi', ei', δ', h'⟩ := J'
  obtain rfl : v = v' := hv
  obtain rfl : e = e' := Equiv.ext fun x => congrArg Prod.fst (he (x, true))
  obtain rfl : o = o' := funext fun x => by
    have h : (true == o x) = (true == o' x) := congrArg Prod.snd (he (x, true))
    simpa using h
  obtain rfl : vi = vi' := funext fun v => MulEquiv.ext fun g => Subtype.ext (hg ⟨v, g⟩)
  obtain rfl : δ = δ' := funext fun x => Subtype.ext (hδ x)
  obtain rfl : ei = ei' := funext fun x => MulEquiv.ext fun c => by
    have h1 := congrArg (value hO') ((h (x, true) c).symm.trans (h' (x, true) c))
    exact value_edgeImage_injective hO' _ (mul_left_cancel (mul_right_cancel h1))
  rfl

/-- A bijection of the edges with a direction that respects the change of direction comes from a
bijection of the edges. -/
theorem exists_equiv_of_not {A B : Type*} (f : A × Bool ≃ B × Bool)
    (hf : ∀ x, f (x.1, !x.2) = ((f x).1, !(f x).2)) :
    ∃ (g : A ≃ B) (o : A → Bool), ∀ x, f x = (g x.1, x.2 == o x.1) := by
  have key : ∀ a b, f (a, b) = ((f (a, true)).1, b == (f (a, true)).2) := by
    rintro a (_ | _)
    · exact (hf (a, true)).trans (by simp)
    · simp
  refine ⟨.ofBijective (fun a => (f (a, true)).1) ⟨fun a a' h => ?_, fun b => ?_⟩,
    fun a => (f (a, true)).2, fun x => key x.1 x.2⟩
  · refine congrArg Prod.fst (f.injective (a₁ := (a, true))
      (a₂ := (a', (f (a, true)).2 == (f (a', true)).2)) ?_)
    rw [key a']
    refine Prod.ext h ?_
    cases (f (a, true)).2 <;> cases (f (a', true)).2 <;> rfl
  · obtain ⟨⟨a, s⟩, h⟩ := f.surjective (b, true)
    exact ⟨a, congrArg Prod.fst ((key a s).symm.trans h)⟩

/-- Two groups with the same image in a third one are isomorphic. -/
theorem exists_mulEquiv_of_range_eq {A B G : Type*} [Group A] [Group B] [Group G] {f : A →* G}
    {g : B →* G} (hf : Function.Injective f) (hg : Function.Injective g) (h : f.range = g.range) :
    ∃ φ : A ≃* B, ∀ a, g (φ a) = f a :=
  ⟨(MonoidHom.ofInjective hf).trans ((MulEquiv.subgroupCongr h).trans
    (MonoidHom.ofInjective hg).symm), fun _ => congrArg Subtype.val
      ((MonoidHom.ofInjective hg).apply_symm_apply _)⟩

end OfIso

section ToIso

variable (I : GraphGroup.Iso Γ Γ')

/-- The isomorphism of the edge groups that belongs to an isomorphism of the proofs. -/
theorem exists_edgeIso {e : O} {y : O' × Bool} (hy : I.dartEquiv e = dart Γ' y) :
    ∃ φ : (graph hO).edgeGroup e ≃* (graph hO').edgeGroup y.1, ∀ c : Γ.edge e,
      value hO' (edgeImage hO' y (φ c)) =
        (I.conj e)⁻¹ * I.grpEquiv _ ⟨c, Γ.edge_le e c.2⟩ * I.conj e := by
  let f : Γ.edge e →* K' := (MulAut.conj (I.conj e)⁻¹).toMonoidHom.comp
    ((Γ'.grp _).subtype.comp ((I.grpEquiv _).toMonoidHom.comp (Subgroup.inclusion (Γ.edge_le e))))
  let g : (graph hO').edgeGroup y.1 →* K' := 
    (Γ'.grp (source (Γ := graph hO') y)).subtype.comp (edgeHom (Γ := graph hO') y)
  have hf : ∀ c : Γ.edge e, f c = (I.conj e)⁻¹ * I.grpEquiv _ ⟨c, Γ.edge_le e c.2⟩ * I.conj e :=
    fun c => congrArg (_ * ·) (inv_inv (I.conj e))
  have hrange : f.range = g.range := by
    ext k
    refine .trans ⟨?_, fun hk => ?_⟩ (mem_edge_iff hO' y)
    · rintro ⟨c, rfl⟩
      rw [hf, ← hy]
      exact (I.edge_iff e ⟨c, Γ.edge_le e c.2⟩).1 c.2
    · rw [← hy] at hk
      obtain ⟨a, ha⟩ := (I.grpEquiv _).surjective ⟨I.conj e * k * (I.conj e)⁻¹,
        mul_mem (mul_mem (I.conj_mem e) (I.src_eq e ▸ Γ'.edge_le _ hk)) (inv_mem (I.conj_mem e))⟩
      have hk' : (I.conj e)⁻¹ * I.grpEquiv _ a * I.conj e = k := by
        rw [ha]
        group
      exact ⟨⟨a, (I.edge_iff e a).2 (hk' ▸ hk)⟩, (hf _).trans hk'⟩
  have hinj : Function.Injective f := (MulAut.conj (I.conj e)⁻¹).injective.comp
    (Subtype.val_injective.comp ((I.grpEquiv _).injective.comp (Subgroup.inclusion_injective _)))
  obtain ⟨φ, hφ⟩ := exists_mulEquiv_of_range_eq hinj (value_edgeImage_injective hO' y) hrange
  exact ⟨φ, fun c => (hφ c).trans (hf c)⟩

/-- An isomorphism of the proofs is determined by the bijections and the values. -/
theorem graphGroupIso_ext {I I' : GraphGroup.Iso Γ Γ'} (hv : I.vertexEquiv = I'.vertexEquiv)
    (hd : I.dartEquiv = I'.dartEquiv) (hg : ∀ v g, (I.grpEquiv v g : K') = I'.grpEquiv v g)
    (hc : I.conj = I'.conj) : I = I' := by
  obtain ⟨v, d, _, _, g, c, _, _, _⟩ := I
  obtain ⟨v', d', _, _, g', c', _, _, _⟩ := I'
  obtain rfl : v = v' := hv
  obtain rfl : d = d' := hd
  obtain rfl : g = g' := funext fun v => MulEquiv.ext fun x => Subtype.ext (hg v x)
  obtain rfl : c = c' := hc
  rfl

/-- Every isomorphism of the proofs comes from an official one. -/
theorem ofIso_surjective : Function.Surjective (ofIso (hO := hO) (hO' := hO')) := by
  intro I
  obtain ⟨g, o, hgo⟩ := exists_equiv_of_not
    ((dartEquiv hO).trans (I.dartEquiv.trans (dartEquiv hO').symm)) (fun x => by
      show (dartEquiv hO').symm (I.dartEquiv (dart Γ (x.1, !x.2))) = _
      rw [← rev_dart hO, ← I.rev_eq, dartEquiv_symm_rev]
      rfl)
  have hd : ∀ x, I.dartEquiv (dart Γ x) = dart Γ' (g x.1, x.2 == o x.1) := fun x =>
    (Equiv.symm_apply_eq (dartEquiv hO')).1 (hgo x)
  have hsrc : ∀ x, source (Γ := graph hO') (g x.1, x.2 == o x.1) =
      I.vertexEquiv (source (Γ := graph hO) x) := fun x => by
    rw [← src_dart, ← src_dart, ← hd, I.src_eq]
  choose φ hφ using fun e => exists_edgeIso hO hO' I (hd (e, true))
  let J : BassSerre.Iso (graph hO) (graph hO') :=
    { vertex := I.vertexEquiv
      edge := g
      isOriented := o
      vertexIso := I.grpEquiv
      edgeIso := φ
      δ := fun x => (⟨I.conj (dart Γ x), by
        rw [hsrc, ← src_dart]
        exact I.conj_mem _⟩ : Γ'.grp _)
      map_edgeHom := fun x c => value_ext hO' (hsrc x).symm (by
        show value hO' ⟨_, I.grpEquiv _ (edgeHom x c)⟩ = I.conj (dart Γ x) *
          value hO' (edgeImage hO' (g x.1, x.2 == o x.1) (φ x.1 c)) * (I.conj (dart Γ x))⁻¹
        obtain ⟨e, _ | _⟩ := x
        · refine (I.tr_eq e c c.2).trans (congrArg (_ * · * _) ?_)
          rw [← hφ e c, show I.dartEquiv e = _ from hd (e, true), tr_value]
          exact congrArg (fun b => value hO' (edgeImage hO' (g e, b) (φ e c))) (by simp)
        · rw [hφ]
          show (I.grpEquiv _ ⟨c, Γ.edge_le e c.2⟩ : K') = I.conj e * _ * (I.conj e)⁻¹
          group) }
  refine ⟨J, graphGroupIso_ext rfl (Equiv.ext fun d => ?_) (fun _ _ => rfl) (funext fun d => ?_)⟩
  · obtain ⟨x, rfl⟩ := (dartEquiv hO).surjective d
    exact (ofIso_dartEquiv J x).trans (hd x).symm
  · exact congrArg I.conj ((dartEquiv hO).apply_symm_apply d)

end ToIso

/-- **Isomorphisms of graphs of groups.**  The official isomorphisms are those of the proofs. -/
def isoEquiv : BassSerre.Iso (graph hO) (graph hO') ≃ GraphGroup.Iso Γ Γ' :=
  .ofBijective ofIso ⟨fun J J' h => iso_ext (congrArg GraphGroup.Iso.vertexEquiv h)
    (fun x => (dartEquiv hO').injective ((ofIso_dartEquiv J x).symm.trans
      ((congrArg (fun I : GraphGroup.Iso Γ Γ' => I.dartEquiv (dart Γ x)) h).trans
        (ofIso_dartEquiv J' x))))
    (fun p => congrArg (fun I : GraphGroup.Iso Γ Γ' => (I.grpEquiv p.1 p.2 : K')) h)
    (fun x => (ofIso_conj J x).symm.trans
      ((congrArg (fun I : GraphGroup.Iso Γ Γ' => I.conj (dart Γ x)) h).trans (ofIso_conj J' x))),
    ofIso_surjective hO hO'⟩

/-- Corresponding isomorphisms have the same bijections of the vertices and of the darts, the same
isomorphisms of the vertex groups and the same conjugating elements. -/
theorem isoEquiv_apply (J : BassSerre.Iso (graph hO) (graph hO')) :
    (isoEquiv hO hO' J).vertexEquiv = J.vertex ∧
      (∀ x, (isoEquiv hO hO' J).dartEquiv (dart Γ x) = dart Γ' (J.dart x)) ∧
      (∀ v g, ((isoEquiv hO hO' J).grpEquiv v g : K') = (J.vertexIso v g : Γ'.grp _)) ∧
      ∀ x, (isoEquiv hO hO' J).conj (dart Γ x) = (J.δ x : Γ'.grp _) :=
  ⟨rfl, ofIso_dartEquiv J, fun _ _ => rfl, ofIso_conj J⟩

end Published3.Links.GraphGroups
