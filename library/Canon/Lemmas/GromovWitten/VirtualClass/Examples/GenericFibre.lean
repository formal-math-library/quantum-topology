/-
The stable maps to the sphere with given different branch points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.SphereMap
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Existence
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Genus
import Canon.Lemmas.GromovWitten.VirtualClass.LimitMap
import Canon.Lemmas.GromovWitten.VirtualClass.SimpleBranchPoints

/-!
# The generic fibre of the branch map

The branch map sends a stable map of genus `g` and degree `d > 0` to its `r = 2 g - 2 + 2 d` branch
points.  Over `r` different points lie finitely many isomorphism classes, those of the connected
covers of degree `d` with one simple critical point over each of them.  A class counts with one over
the number of its automorphisms.  The sum is a Hurwitz number: the number of sequences of `r`
transpositions of `d` letters with product one that generate a transitive group, divided by `d!`.

The proof numbers the poles; then the covers have no automorphisms and are known by their monodromy.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Moduli.cardAut`: the number of automorphisms.

## Main results

* `GromovWitten.FixedMaps.StableMap.Moduli.finsum_inv_cardAut`: the generic fibre.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold Nat

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n d r : ℕ} {f : StableMap g 0 d}

namespace StableMap

/-- **The framed cover** of a stable map with different branch points and numbered poles. -/
theorem exists_framedCover (hd : 0 < d) {b : Fin r → ℂ} (hb : Injective b)
    (h : branchPoints f.curve f.toFun = Finset.univ.val.map fun j => (b j : OnePoint ℂ))
    {p : Fin d → f.curve.carrier} (hp : Injective p) (hp' : range p = f.toFun ⁻¹' {∞}) :
    ∃ (C : FramedCover b fun _ : Fin d => 1)
      (e : RiemannSurface.Biholomorph C.carrier f.curve.carrier),
      (∀ i, e.toEquiv (C.pole i) = p i) ∧ ∀ x, C.toFun x = coordinate (f.toFun (e.toEquiv x)) := by
  have hb' : Injective fun j => (b j : OnePoint ℂ) := coe_injective.comp hb
  obtain ⟨hn, c, hc, hc1, hc0⟩ := (branchPoints_eq_iff hd hb').1 h
  have := f.connectedSpace_carrier hn
  have hpole := (ncard_preimage_infty hd hb h).2
  have hpi : ∀ x, (∀ i, p i ≠ x) ↔ f.toFun x ≠ ∞ := fun x => by
    rw [← not_iff_not, not_not]
    push Not
    exact Set.ext_iff.1 hp' x
  have hcont := f.mdifferentiable.continuous
  have key : ∀ x, f.toFun x ≠ ∞ → RiemannSurface.order
      (fun y => coordinate (f.toFun y) - coordinate (f.toFun x)) x =
        ((mapRamification f.toFun x + 1 : ℤ) : WithTop ℤ) := fun x hx => by
    classical
    have ht : RiemannSurface.order
        (fun y => coordinate (f.toFun y) - coordinate (f.toFun x)) x ≠ ⊤ := fun h' =>
      not_const_of_nodup hd (h ▸ Finset.univ.nodup.map hb') x
        (eq_of_order_sub_eq_top f.mdifferentiable h')
    have h1 := order_sub_untop₀_sub_one (P := Finset.univ.image p)
      (f := fun y => coordinate (f.toFun y))
      (fun y hy => mdifferentiableAt_coordinate (f.mdifferentiable y)
        ((hpi y).1 fun i hi => hy (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)))
      (fun hx' => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hx'
        exact (hpi x).2 hx i hi) ht
    rw [mapRamification_eq hcont.continuousAt hx, ← h1, sub_add_cancel,
      WithTop.coe_untop₀_of_ne_top ht]
  refine ⟨{ carrier := f.curve.carrier
            pole := p
            injective_pole := hp
            toFun := fun x => coordinate (f.toFun x)
            crit := c
            isSimpleCover :=
              { pos := fun _ => one_pos
                injective := fun i j hij => hb' (by
                  show (b i : OnePoint ℂ) = b j
                  rw [← hc, ← hc, hij])
                mdifferentiableAt := fun x hx => mdifferentiableAt_coordinate (f.mdifferentiable x)
                  ((hpi x).1 hx)
                order_mark := fun i => hpole (p i) (hp'.subset (mem_range_self i))
                order_crit := fun j => by
                  rw [key _ (by rw [hc]; exact coe_ne_infty _), hc1]
                  rfl
                order_eq_one := fun x hx hx' => by
                  rw [key x ((hpi x).1 hx), hc0 x fun ⟨j, hj⟩ => hx' j hj]
                  rfl }
            apply_crit := fun j => by rw [hc, coordinate_coe]
            coord := fun _ y => (coordinate (f.toFun y))⁻¹
            order_coord := fun i => ?_
            tendsto_coord := fun i => ?_ }, biholRefl _, fun _ => rfl, fun _ => rfl⟩
  · have h1 : RiemannSurface.order (fun y => (coordinate (f.toFun y))⁻¹) (p i) =
        -RiemannSurface.order (fun y => coordinate (f.toFun y)) (p i) := meromorphicOrderAt_inv
    rw [h1, hpole (p i) (hp'.subset (mem_range_self i))]
    rfl
  · have h0 : f.toFun (p i) ≠ (0 : ℂ) := fun h0 => coe_ne_infty (0 : ℂ)
      (h0.symm.trans (hp'.subset (mem_range_self i)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.preimage_mem_nhds
      (isOpen_ne.mem_nhds h0)), nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range p).to_subtype]
      with y hy hyp
    have h1 : f.toFun y ≠ ∞ := fun h1 => hyp.2 (hp'.superset h1)
    have h2 : coordinate (f.toFun y) ≠ 0 := fun h2 => hy (by
      show f.toFun y = _
      rw [← coe_coordinate h1, h2])
    rw [pow_one, mul_inv_cancel₀ h2]

/-- **The stable map of a framed cover.** -/
theorem exists_of_framedCover (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {b : Fin r → ℂ}
    (hb : Injective b) (C : FramedCover b fun _ : Fin d => 1) :
    ∃ (f : StableMap g 0 d) (e : RiemannSurface.Biholomorph C.carrier f.curve.carrier),
      branchPoints f.curve f.toFun = Finset.univ.val.map (fun j => (b j : OnePoint ℂ)) ∧
      (range fun i => e.toEquiv (C.pole i)) = f.toFun ⁻¹' {∞} ∧
        ∀ x ∉ range C.pole, f.toFun (e.toEquiv x) = C.toFun x := by
  classical
  set T : C.carrier → OnePoint ℂ := fun x => if x ∈ range C.pole then ∞ else C.toFun x with hTdef
  have hTP : ∀ x ∈ range C.pole, T x = ∞ := fun x hx => if_pos hx
  have hTn : ∀ x ∉ range C.pole, T x = C.toFun x := fun x hx => if_neg hx
  have hT : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) T := mdifferentiable_of_order_neg (finite_range C.pole)
    (fun x hx => C.mdifferentiableAt hx) (by rintro _ ⟨i, rfl⟩; exact C.order_pole_neg i) hTP hTn
  have hinf : T ⁻¹' {∞} = range C.pole := Set.ext fun x => ⟨fun hx => by_contra fun h =>
    coe_ne_infty (C.toFun x) ((hTn x h).symm.trans hx), hTP x⟩
  have hcard : (T ⁻¹' {∞}).ncard = d := by
    rw [hinf, ← Nat.card_coe_set_eq, Nat.card_range_of_injective C.injective_pole, Nat.card_fin]
  -- near a point the coordinate of the map is the function
  have hord : ∀ x (a : ℂ), RiemannSurface.order (fun y => coordinate (T y) - a) x =
      RiemannSurface.order (fun y => C.toFun y - a) x := fun x a => by
    refine meromorphicOrderAt_congr ?_
    filter_upwards [(tendsto_chartAt_symm_punctured x).eventually
      (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range C.pole).to_subtype)] with w hw
    simp only [comp_apply, hTn _ hw.2, coordinate_coe]
  have hpole : ∀ x, T x = ∞ → RiemannSurface.order (fun y => coordinate (T y)) x = -1 :=
    fun x hx => by
    obtain ⟨i, rfl⟩ := hinf.subset hx
    have h1 := hord (C.pole i) 0
    simp only [sub_zero] at h1
    exact h1.trans (C.isSimpleCover.order_mark i)
  have hram : ∀ x, mapRamification T x = if x ∈ range C.crit then 1 else 0 := fun x => by
    rw [← C.ramification_eq]
    by_cases hx : T x = ∞
    · rw [mapRamification_eq_zero hT.continuous.continuousAt hx (hpole x hx)]
      obtain ⟨i, rfl⟩ := hinf.subset hx
      exact (ramification_eq_zero (C.order_pole_neg i)).symm
    · rw [mapRamification_eq hT.continuous.continuousAt hx, ramification, hord, ramification,
        hTn x fun h => hx (hTP x h), coordinate_coe]
  have hconst : ∀ x, ¬ ∀ y ∈ connectedComponent x, T y = T x := fun x hx => by
    rw [PreconnectedSpace.connectedComponent_eq_univ] at hx
    obtain ⟨y, hy⟩ := C.dense_body.nonempty
    have hyP : y ∉ range C.pole := fun ⟨i, hi⟩ => hy.1 ⟨i, hi⟩
    have h1 := (hx y trivial).trans (hx (C.pole ⟨0, hd⟩) trivial).symm
    rw [hTn y hyP, hTP _ (mem_range_self _)] at h1
    exact coe_ne_infty _ h1
  obtain ⟨hsum, hK⟩ := sum_genus_of_connected (X := C.carrier)
  let f : StableMap g 0 d :=
    { curve :=
        { carrier := C.carrier
          nodes := 0
          node := Fin.elim0
          mark := Fin.elim0
          injective_branch := fun p => p.1.elim0
          injective_mark := fun i => i.elim0
          mark_ne_branch := fun i => i.elim0 }
      toFun := T
      connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
      genus_eq := by
        have h1 := C.genus
        simp only [Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h1
        rw [hsum, hK]
        change Surface.genus C.carrier + 0 + 1 = _
        omega
      mdifferentiable := hT
      toFun_node := fun k => k.elim0
      finite_ncard_ne := by
        have h1 := RiemannSurfaceFibre.finite_ncard_preimage_ne hT (q := ∞) fun x hx =>
          exists_injOn_of_order_coordinate hx (hpole x hx)
        rwa [hcard] at h1
      stable := fun x hx => (hconst x hx).elim }
  have h1 : ∀ j, mapRamification T (C.crit j) = 1 := fun j => by
    rw [hram, if_pos (mem_range_self j)]
  have h0 : ∀ x ∉ range C.crit, mapRamification T x = 0 := fun x hx => by rw [hram, if_neg hx]
  have h2 : ∀ j, T (C.crit j) = b j := fun j => by
    rw [hTn _ fun ⟨i, hi⟩ => C.isSimpleCover.mark_ne i j hi, C.apply_crit]
  exact ⟨f, biholRefl _, (branchPoints_eq_iff (f := f) hd (coe_injective.comp hb)).2
    ⟨rfl, C.crit, h2, h1, h0⟩, hinf.symm, hTn⟩

/-- A biholomorphism of covers with simple poles that respects the poles and the functions respects
the coordinates. -/
theorem isIso_of_one {b : Fin r → ℂ} {C D : FramedCover b fun _ : Fin d => 1}
    {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (hpole : ∀ i, e.toEquiv (C.pole i) = D.pole i)
    (happly : ∀ x ∉ range C.pole, D.toFun (e.toEquiv x) = C.toFun x) : C.IsIso D e := by
  refine ⟨hpole, happly, fun i => ?_⟩
  have h1 := C.tendsto_coord i
  have h2 : Tendsto e.toEquiv (𝓝[≠] C.pole i) (𝓝[≠] D.pole i) := by
    rw [← hpole]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((e.mdifferentiable_toFun.continuous.tendsto _).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy => e.toEquiv.injective.ne hy)
  have h3 := ((D.tendsto_coord i).comp h2).div h1 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [h1.eventually_ne one_ne_zero,
    nhdsNE_of_nhdsNE_sdiff_finite univ_mem (finite_range C.pole).to_subtype] with y hy hyP
  rw [Pi.div_apply, comp_apply, happly y hyP.2, pow_one, pow_one,
    mul_div_mul_left _ _ (left_ne_zero_of_mul hy)]

/-- Isomorphisms of the framed covers are the isomorphisms of the stable maps that respect the
numbers of the poles. -/
theorem exists_isIso_iff {f' : StableMap g 0 d} (hf : f.curve.nodes = 0) (hf' : f'.curve.nodes = 0)
    {b : Fin r → ℂ} {p : Fin d → f.curve.carrier} {p' : Fin d → f'.curve.carrier}
    (hp : range p = f.toFun ⁻¹' {∞}) (hp' : range p' = f'.toFun ⁻¹' {∞})
    {C D : FramedCover b fun _ : Fin d => 1}
    {e : RiemannSurface.Biholomorph C.carrier f.curve.carrier}
    {e' : RiemannSurface.Biholomorph D.carrier f'.curve.carrier}
    (h : (∀ i, e.toEquiv (C.pole i) = p i) ∧ ∀ x, C.toFun x = coordinate (f.toFun (e.toEquiv x)))
    (h' : (∀ i, e'.toEquiv (D.pole i) = p' i) ∧
      ∀ x, D.toFun x = coordinate (f'.toFun (e'.toEquiv x)))
    (a : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier) :
    C.IsIso D (biholTrans (biholTrans e a) (biholSymm e')) ↔
      IsIso f f' a ∧ ∀ i, a.toEquiv (p i) = p' i := by
  have : IsEmpty (Fin f.curve.nodes) := by rw [hf]; infer_instance
  have : IsEmpty (Fin f'.curve.nodes) := by rw [hf']; infer_instance
  have hpole : (∀ i, (biholTrans (biholTrans e a) (biholSymm e')).toEquiv (C.pole i) = D.pole i) ↔
      ∀ i, a.toEquiv (p i) = p' i := forall_congr' fun i => by
    rw [← h.1, ← h'.1]
    exact e'.toEquiv.symm_apply_eq
  have hrange : ∀ x, x ∈ range C.pole ↔ f.toFun (e.toEquiv x) = ∞ := fun x => by
    have h1 := Set.ext_iff.1 hp (e.toEquiv x)
    rw [mem_preimage, mem_singleton_iff] at h1
    rw [← h1]
    simp only [mem_range, ← h.1, e.toEquiv.injective.eq_iff]
  have hval : ∀ x, D.toFun ((biholTrans (biholTrans e a) (biholSymm e')).toEquiv x) =
      coordinate (f'.toFun (a.toEquiv (e.toEquiv x))) := fun x => by
    rw [h'.2]
    exact congrArg (fun y => coordinate (f'.toFun y)) (e'.toEquiv.apply_symm_apply _)
  constructor
  · intro hi
    have h1 := hpole.1 hi.pole
    refine ⟨⟨?_, fun i => i.elim0, fun x => ?_⟩, h1⟩
    · rw [NodalCurve.nodePairs, NodalCurve.nodePairs, range_eq_empty, range_eq_empty, image_empty]
    · obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
      by_cases hx : f.toFun (e.toEquiv x) = ∞
      · obtain ⟨i, hi⟩ := hp.superset hx
        rw [hx, ← hi, h1]
        exact hp'.subset (mem_range_self i)
      · have h2 := hi.apply x fun h' => hx ((hrange x).1 h')
        rw [hval, h.2] at h2
        have h3 : f'.toFun (a.toEquiv (e.toEquiv x)) ≠ ∞ := fun h3 => by
          obtain ⟨i, hi⟩ := hp'.superset h3
          rw [← h1] at hi
          exact hx (hp.subset ⟨i, a.toEquiv.injective hi⟩)
        rw [← coe_coordinate h3, h2, coe_coordinate hx]
  · rintro ⟨hi, h1⟩
    refine isIso_of_one (hpole.2 h1) fun x _ => ?_
    rw [hval, hi.2.2, h.2]

end StableMap

/-- The **number of automorphisms** of the stable maps of a class. -/
def StableMap.Moduli.cardAut {n : ℕ} (x : StableMap.Moduli g n d) : ℕ :=
  Quotient.liftOn x (fun f => Nat.card {e // StableMap.IsIso f f e}) fun f f' ⟨e, h⟩ =>
    Nat.card_congr
      { toFun := fun a => ⟨biholTrans (biholTrans (biholSymm e) a.1) e, (h.symm.trans a.2).trans h⟩
        invFun := fun a => ⟨biholTrans (biholTrans e a.1) (biholSymm e),
          (h.trans a.2).trans h.symm⟩
        left_inv := fun a => Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => by
          simp [biholTrans, biholSymm]))
        right_inv := fun a => Subtype.ext (biholomorph_toEquiv_injective (Equiv.ext fun x => by
          simp [biholTrans, biholSymm])) }

/-- The number of numberings of a finite set. -/
private theorem card_numbering {X : Type*} {S : Set X} (hd : 0 < d) (hS : S.ncard = d) :
    Nat.card {p : Fin d → X // Injective p ∧ range p = S} = d ! := by
  have hS' : Nat.card S = d := hS
  have := Nat.finite_of_card_ne_zero (hS'.trans_ne hd.ne')
  have E : {p : Fin d → X // Injective p ∧ range p = S} ≃ (Fin d ≃ S) :=
    { toFun := fun p => (Equiv.ofInjective p.1 p.2.1).trans (Equiv.setCongr p.2.2)
      invFun := fun e => ⟨fun i => e i, Subtype.val_injective.comp e.injective, by
        rw [← comp_def, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]⟩
      left_inv := fun p => rfl
      right_inv := fun e => Equiv.ext fun i => rfl }
  rw [Nat.card_congr (E.trans ((Equiv.refl _).equivCongr (Finite.equivFinOfCardEq hS'))),
    Nat.card_perm, Nat.card_fin]

/-- Möbius transformations respect the number of automorphisms. -/
theorem StableMap.Moduli.cardAut_gl_smul (A : GL (Fin 2) ℂ) (x : StableMap.Moduli g n d) :
    (A • x).cardAut = x.cardAut :=
  Quotient.inductionOn x fun _ => Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ =>
      smul_left_cancel_iff A)

/-- The stable maps over different points of the plane. -/
private theorem StableMap.finsum_inv_cardAut_coe (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    {b : Fin r → ℂ} (hb : Injective b) :
    {x : StableMap.Moduli g 0 d |
      x.branchPoints = Finset.univ.val.map fun j => (b j : OnePoint ℂ)}.Finite ∧
      ∑ᶠ x ∈ {x : StableMap.Moduli g 0 d |
        x.branchPoints = Finset.univ.val.map fun j => (b j : OnePoint ℂ)}, (x.cardAut : ℚ)⁻¹ =
          (factorisations (fun _ : Fin d => 1) r).ncard / d ! := by
  classical
  obtain ⟨M, hM, hiso⟩ := FramedCover.exists_monodromy hb (w := fun _ : Fin d => 1)
    (fun _ => one_pos) hd
  set B : Multiset (OnePoint ℂ) := Finset.univ.val.map fun j => (b j : OnePoint ℂ) with hB
  set S := {x : StableMap.Moduli g 0 d | x.branchPoints = B}
  set T := factorisations (fun _ : Fin d => 1) r
  let f (x : S) : StableMap g 0 d := x.1.out
  have hfx (x : S) : (f x).toModuli = x.1 := Quotient.out_eq x.1
  have hf (x : S) : FixedMaps.branchPoints (f x).curve (f x).toFun = B := by
    have h1 := x.2
    rw [← hfx x] at h1
    exact h1
  have hn (x : S) : (f x).curve.nodes = 0 :=
    ((branchPoints_eq_iff hd (coe_injective.comp hb)).1 (hf x)).1
  let N (x : S) : Type :=
    {p : Fin d → (f x).curve.carrier // Injective p ∧ range p = (f x).toFun ⁻¹' {∞}}
  have hN (x : S) : Nat.card (N x) = d ! :=
    card_numbering hd (ncard_preimage_infty hd hb (hf x)).1
  choose C e hC using fun (x : S) (p : N x) => exists_framedCover hd hb (hf x) p.2.1 p.2.2
  let K (x : S) (p : N x) : Fin r → Equiv.Perm (Σ _ : Fin d, Fin 1) := M (C x p)
  have key (x x' : S) (p : N x) (p' : N x') := exists_isIso_iff (hn x) (hn x') p.2.2 p'.2.2 (hC x p)
    (hC x' p')
  have hK (x x' : S) (p : N x) (p' : N x') : K x p = K x' p' ↔
      ∃ a, IsIso (f x) (f x') a ∧ ∀ i, a.toEquiv (p.1 i) = p'.1 i := by
    refine (hiso _ _).1.trans ⟨fun ⟨ψ, hψ⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, (key x x' p p' a).2 ha⟩⟩
    refine ⟨biholTrans (biholTrans (biholSymm (e x p)) ψ) (e x' p'), (key x x' p p' _).1 ?_⟩
    convert hψ
    exact biholomorph_toEquiv_injective (Equiv.ext fun y => by simp [biholTrans, biholSymm])
  have huniq (x : S) (p p' : N x) (a a')
      (ha : IsIso (f x) (f x) a ∧ ∀ i, a.toEquiv (p.1 i) = p'.1 i)
      (ha' : IsIso (f x) (f x) a' ∧ ∀ i, a'.toEquiv (p.1 i) = p'.1 i) : a = a' := by
    have h1 := (hiso (C x p) (C x p')).2 _ _ ((key x x p p' a).2 ha) ((key x x p p' a').2 ha')
    refine biholomorph_toEquiv_injective (Equiv.ext fun y => ?_)
    have h2 := congrArg (fun ψ => (e x p').toEquiv (ψ.toEquiv ((e x p).toEquiv.symm y))) h1
    simpa [biholTrans, biholSymm] using h2
  -- the factorisations of one class
  have hcard (x : S) : x.1.cardAut * Nat.card (range (K x)) = d ! := by
    have h1 : x.1.cardAut = Nat.card {a // IsIso (f x) (f x) a} := by
      conv_lhs => rw [← hfx x]
      rfl
    rw [h1, ← hN x, ← Nat.card_prod]
    choose σ hσ using fun τ : range (K x) => τ.2
    have hmem (a : {a // IsIso (f x) (f x) a}) (p : N x) :
        Injective (fun i => a.1.toEquiv (p.1 i)) ∧
          range (fun i => a.1.toEquiv (p.1 i)) = (f x).toFun ⁻¹' {∞} := by
      refine ⟨a.1.toEquiv.injective.comp p.2.1, ?_⟩
      rw [← comp_def, range_comp, p.2.2]
      ext y
      obtain ⟨y, rfl⟩ := a.1.toEquiv.surjective y
      rw [a.1.toEquiv.injective.mem_set_image, mem_preimage, mem_preimage, a.2.2.2]
    refine Nat.card_eq_of_bijective (fun q : {a // IsIso (f x) (f x) a} × range (K x) =>
      (⟨fun i => q.1.1.toEquiv ((σ q.2).1 i), hmem q.1 (σ q.2)⟩ : N x)) ⟨?_, fun p => ?_⟩
    · rintro ⟨a, τ⟩ ⟨a', τ'⟩ h
      have h2 : ∀ i, a.1.toEquiv ((σ τ).1 i) = a'.1.toEquiv ((σ τ').1 i) := fun i =>
        congrFun (congrArg Subtype.val h) i
      have h3 : τ = τ' := by
        refine Subtype.ext ((hσ τ).symm.trans (((hK x x _ _).2 ⟨a.1, a.2, fun i => rfl⟩ :
          K x (σ τ) = K x ⟨_, hmem a (σ τ)⟩).trans (((hK x x _ _).2 ⟨a'.1, a'.2, fun i =>
            (h2 i).symm⟩ : K x (σ τ') = K x ⟨_, hmem a (σ τ)⟩).symm.trans (hσ τ'))))
      subst h3
      exact Prod.ext (Subtype.ext (huniq x (σ τ) ⟨_, hmem a' (σ τ)⟩ _ _ ⟨a.2, h2⟩
        ⟨a'.2, fun _ => rfl⟩)) rfl
    · obtain ⟨a, ha, hap⟩ := (hK x x _ _).1 (hσ ⟨_, p, rfl⟩)
      exact ⟨(⟨a, ha⟩, ⟨_, p, rfl⟩), Subtype.ext (funext hap)⟩
  have hinj (x x' : S) (p : N x) (p' : N x') (h : K x p = K x' p') : x = x' := by
    obtain ⟨a, ha, -⟩ := (hK x x' p p').1 h
    exact Subtype.ext ((hfx x).symm.trans ((toModuli_eq_iff.2 ⟨a, ha⟩).trans (hfx x')))
  have hmem (x : S) (p : N x) : K x p ∈ T := hM.subset (mem_range_self _)
  have hne (x : S) : Nonempty (N x) := (Nat.card_pos_iff.1 (by
    rw [hN]
    exact d.factorial_pos)).1
  have hS : Finite S := Finite.of_injective (fun x => (⟨K x (hne x).some, hmem x _⟩ : T))
    fun x x' h => hinj _ _ _ _ (congrArg Subtype.val h)
  refine ⟨S.toFinite, ?_⟩
  let := Fintype.ofFinite S
  have htotal : T.ncard = ∑ x : S, Nat.card (range (K x)) := by
    rw [← Nat.card_sigma, ← Nat.card_coe_set_eq]
    refine (Nat.card_eq_of_bijective (fun q : Σ x : S, range (K x) => (⟨q.2.1, by
      obtain ⟨p, hp⟩ := q.2.2
      exact hp ▸ hmem _ p⟩ : T)) ⟨?_, ?_⟩).symm
    · rintro ⟨x, τ, p, rfl⟩ ⟨x', τ', p', rfl⟩ h
      have h1 : K x p = K x' p' := congrArg Subtype.val h
      obtain rfl := hinj x x' p p' h1
      exact congrArg (Sigma.mk x) (Subtype.ext h1)
    · rintro ⟨τ, hτ⟩
      obtain ⟨D, rfl⟩ := hM.superset hτ
      obtain ⟨f₀, e₀, h₀, hp₀, hf₀⟩ := exists_of_framedCover hd hr hb D
      let x : S := ⟨f₀.toModuli, h₀⟩
      obtain ⟨a, ha⟩ := toModuli_eq_iff.1 (hfx x).symm
      have hp : Injective (fun i => a.toEquiv (e₀.toEquiv (D.pole i))) ∧
          range (fun i => a.toEquiv (e₀.toEquiv (D.pole i))) = (f x).toFun ⁻¹' {∞} := by
        refine ⟨a.toEquiv.injective.comp (e₀.toEquiv.injective.comp D.injective_pole), ?_⟩
        have h1 : range (fun i => a.toEquiv (e₀.toEquiv (D.pole i))) =
            a.toEquiv '' range fun i => e₀.toEquiv (D.pole i) := (range_comp _ _)
        rw [h1, hp₀]
        ext y
        obtain ⟨y, rfl⟩ := a.toEquiv.surjective y
        rw [a.toEquiv.injective.mem_set_image, mem_preimage, mem_preimage, ha.2.2]
      refine ⟨⟨x, _, ⟨_, hp⟩, rfl⟩, Subtype.ext ((hiso _ _).1.2 ⟨biholTrans (biholTrans
        (e x ⟨_, hp⟩) (biholSymm a)) (biholSymm e₀), isIso_of_one (fun i => ?_) fun y hy => ?_⟩)⟩
      · refine (congrArg (fun y => e₀.toEquiv.symm (a.toEquiv.symm y))
          ((hC x ⟨_, hp⟩).1 i)).trans ?_
        simp
      · set z := e₀.toEquiv.symm (a.toEquiv.symm ((e x ⟨_, hp⟩).toEquiv y)) with hz
        have h1 : a.toEquiv (e₀.toEquiv z) = (e x ⟨_, hp⟩).toEquiv y := by simp [hz]
        have h2 := hf₀ z fun ⟨i, hi⟩ => hy ⟨i, (e x ⟨_, hp⟩).toEquiv.injective (by
          rw [(hC x ⟨_, hp⟩).1, ← h1, ← hi])⟩
        rw [(hC x ⟨_, hp⟩).2, ← h1, ha.2.2, h2, coordinate_coe]
        rfl
  rw [htotal, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Nat.cast_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 := hcard x
  have h2 : Nat.card (range (K x)) ≠ 0 := right_ne_zero_of_mul (h1.trans_ne d.factorial_ne_zero)
  rw [← h1, Nat.cast_mul, div_mul_cancel_right₀ (Nat.cast_ne_zero.2 h2)]

/-- **The generic fibre of the branch map.**  Over `r` different points of the sphere lie, up to
isomorphism, finitely many stable maps of genus `g` and degree `d`.  Counted with one over the
number of automorphisms they are as many as the factorisations of the identity into `r`
transpositions of `d` letters that generate a transitive group, divided by `d!`. -/
theorem StableMap.Moduli.finsum_inv_cardAut (hd : 0 < d) {B : Multiset (OnePoint ℂ)} (hB : B.Nodup)
    (hr : B.card + 2 = 2 * g + 2 * d) :
    {x : StableMap.Moduli g 0 d | x.branchPoints = B}.Finite ∧
      ∑ᶠ x ∈ {x : StableMap.Moduli g 0 d | x.branchPoints = B}, (x.cardAut : ℚ)⁻¹ =
        (factorisations (fun _ : Fin d => 1) B.card).ncard / d ! := by
  classical
  obtain ⟨l, rfl⟩ : ∃ l : List (OnePoint ℂ), ↑l = B := ⟨_, B.coe_toList⟩
  rw [Multiset.coe_card] at hr ⊢
  obtain ⟨p, hp⟩ := l.toFinset.finite_toSet.infinite_compl.nonempty
  obtain ⟨A, hA⟩ : ∃ A : GL (Fin 2) ℂ, A • p = ∞ :=
    (OnePoint.exists_mem_SL2 ℂ p).elim fun A h => ⟨_, inv_smul_eq_iff.2 h.symm⟩
  have hl (j : Fin l.length) : A • l.get j ≠ ∞ := fun h => hp (by
    rw [← smul_left_cancel A (h.trans hA.symm)]
    simp)
  let b (j : Fin l.length) : ℂ := coordinate (A • l.get j)
  have hbc (j) : b j = A • l.get j := coe_coordinate (hl j)
  have hb : (Finset.univ.val.map fun j => (b j : OnePoint ℂ)) = (l : Multiset _).map (A • ·) := by
    simp only [hbc]
    rw [Fin.univ_val_map, Multiset.map_coe]
    conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
    rfl
  obtain ⟨h1, h2⟩ := StableMap.finsum_inv_cardAut_coe hd hr (b := b) fun i j h =>
    List.nodup_iff_injective_get.1 (Multiset.coe_nodup.1 hB) (smul_left_cancel A (by
      rw [← hbc, ← hbc, h]))
  have h3 : {x : StableMap.Moduli g 0 d | x.branchPoints = (l : Multiset _).map (A • ·)} =
      (A • ·) '' {x : StableMap.Moduli g 0 d | x.branchPoints = l} := by
    ext x
    obtain ⟨x, rfl⟩ := MulAction.surjective A x
    rw [(MulAction.injective A).mem_set_image, mem_ofPred, StableMap.Moduli.branchPoints_gl_smul,
      (Multiset.map_injective (MulAction.injective A)).eq_iff, mem_ofPred]
  rw [hb, h3] at h1 h2
  refine ⟨h1.of_finite_image (MulAction.injective A).injOn, ?_⟩
  rw [finsum_mem_image (MulAction.injective A).injOn] at h2
  simpa only [StableMap.Moduli.cardAut_gl_smul] using h2

end GromovWitten.FixedMaps
