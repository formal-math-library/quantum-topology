import Canon.Lemmas.HigherFusion.Ribbon.Regions.BundleNerve
import Canon.Lemmas.HigherFusion.Ribbon.Strata.ConstantBundles

/-!
# Bundles over the 1-simplex are the bundles of framed maps

A solidly framed constructible bundle over the 1-simplex with the special fibre `M` and the generic
fibre `D` is given by a framed map from `D` to `M`, the link map at the point `0` of the interval.
Isomorphisms of such bundles that are the identity over the vertices are isomorphisms of the
resolutions `HigherFusion.Region.resolution` of the framed maps.

## Main definitions

* `HigherFusion.Region.Map.bundle f`: the bundle over the 1-simplex of a framed map.
* `HigherFusion.Region.SimplexBundle.gluing b`: the framed map of a bundle over the 1-simplex.
* `HigherFusion.Region.IsBundleChain.chain h`: the chain of bundles over the 1-simplex of a chain of
  isomorphisms of the bundles of framed maps.

## Main results

* `HigherFusion.Region.SimplexBundle.bundle_gluing`
* `HigherFusion.Region.BundleChain.IsRigid.chain_isBundleChain`
-/

open Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (line cube IsSmooth isSmooth_fst)

variable {P Q : ParameterSpace} {D M : Region P} {q : ℕ}

/-- The point of the 1-simplex at which the stratum of the generic fibre is glued. -/
theorem zero_mem_face : (0 : Fin (1 : Fin 2) → ℝ) ∈ face (0 : Fin 2) (1 : Fin 2) :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => rfl⟩

/-- The coordinates of the points of the interval. -/
theorem const_apply_zero (u : Fin (1 : Fin 2) → ℝ) : (fun _ => u (0 : Fin 1)) = u :=
  funext fun k => congrArg u (Subsingleton.elim (0 : Fin 1) k)

namespace Map

/-- A framed map and the identities of its ends. -/
def arrow (f : Map D M) : ∀ i j : Fin 2, i ≤ j → Map (![M, D] j) (![M, D] i)
  | 0, 0, _ => Map.id M
  | 0, 1, _ => f
  | 1, 1, _ => Map.id D

/-- The identities. -/
theorem arrow_self (f : Map D M) : ∀ i, f.arrow i i le_rfl = Map.id (![M, D] i) :=
  Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- The bundle over the 1-simplex of a framed map. -/
def bundle (f : Map D M) : SimplexBundle P 1 :=
  .ofMaps ![M, D] f.arrow f.arrow_self fun i j k h h' => by
    rcases h.lt_or_eq with h₁ | rfl
    · obtain rfl : j = k := by omega
      exact (congrArg (Map.comp · _) (f.arrow_self j)).trans (Map.id_comp _)
    · exact (congrArg (Map.comp _) (f.arrow_self i)).trans (Map.comp_id _)

/-- The resolution along the special fibre is the special fibre. -/
theorem mem_bundle_zero (f : Map D M) (x : (P.prod (cube (0 : Fin 2))).Space) :
    x ∈ f.bundle.U 0 ↔ (x.1, x.2.1) ∈ M.space :=
  and_iff_left ⟨fun k => k.elim0, fun k => k.elim0⟩

/-- The resolution along the generic fibre. -/
theorem mem_bundle_one (f : Map D M) (x : (P.prod (cube (1 : Fin 2))).Space) :
    x ∈ f.bundle.U 1 ↔ (x.1, x.2.1, x.2.2 (0 : Fin 1)) ∈ (resolution D f.U).space :=
  and_congr_right fun _ => and_congr (Fin.forall_fin_one (p := fun k => x.2.2 k ∈ Icc 0 1))
    (Fin.forall_fin_one (p := fun k : Fin 1 => x.2.2 k = 0 →
      (x.1, x.2.1) ∈ (f.arrow ⟨k, k.2.trans one_lt_two⟩ 1 (Fin.le_last _)).U))

/-- The link map of the bundle of a framed map. -/
theorem bundle_link (f : Map D M) {x : P.Space} (hx : x ∈ f.U) :
    f.bundle.link 0 1 (Fin.zero_le 1) (x.1, x.2, 0) = f.ψ x ∧
      f.bundle.frame 0 1 (Fin.zero_le 1) (x.1, x.2, 0) = f.frame x :=
  SimplexBundle.ofMaps_of_mem (D := ![M, D]) (f := f.arrow) (Fin.zero_le 1)
    ((f.mem_bundle_one _).2 ⟨f.subset hx, ⟨le_rfl, zero_le_one⟩, fun _ => hx⟩) zero_mem_face

end Map

namespace SimplexBundle

variable (b : SimplexBundle P 1)

/-- The framed map that glues the generic fibre of a bundle over the 1-simplex to the special
fibre. -/
def gluing (hM : b.fibre 0 = M) (hD : b.fibre 1 = D) : Map D M where
  U := {x | (x.1, x.2, 0) ∈ b.U 1}
  ψ x := b.link 0 1 (Fin.zero_le 1) (x.1, x.2, 0)
  frame x := b.frame 0 1 (Fin.zero_le 1) (x.1, x.2, 0)
  isFramedMap := by
    subst hM hD
    let g (s : P.Point) : (P.prod (cube (1 : Fin 2))).Point := (s, 0)
    have h := Map.isFramedMap_pull ⟨_, _, _, b.isFramedMap 0 1 (Fin.zero_le 1)⟩ (g := g)
      (P.contDiff_vec_retract.prodMk contDiff_const)
    have e₁ : (resolved (b.fibre 1) {x | x.2.2 ∈ face (0 : Fin 2) (1 : Fin 2)}).pull g =
        b.fibre 1 :=
      Region.ext (Set.ext fun x => and_iff_left zero_mem_face) rfl rfl
    have e₂ : ((resolved (b.fibre 0) (b.U 0)).pull (Prod.map id (lower (Fin.zero_le 1)))).pull g =
        b.fibre 0 :=
      Region.ext (Set.ext fun x => and_iff_left_of_imp fun hx => b.generic 0 _ hx
        fun k => k.elim0) rfl rfl
    rw [e₁, e₂] at h
    exact (congrArg (fun U => IsFramedMap (b.fibre 1) _ U _ _)
      (Set.ext fun x => and_iff_left zero_mem_face)).mp h

/-- The resolution along the generic fibre of a bundle over the 1-simplex. -/
theorem mem_one_iff (hM : b.fibre 0 = M) (hD : b.fibre 1 = D) (x : (P.prod line).Space) :
    (x.1, x.2.1, fun _ => x.2.2) ∈ b.U 1 ↔ x ∈ (resolution D (b.gluing hM hD).U).space := by
  subst hD
  have h0 : x.2.2 = 0 → ((x.1, x.2.1, fun _ => x.2.2) : (P.prod (cube (1 : Fin 2))).Space) =
      (x.1, x.2.1, 0) := fun h => Prod.ext rfl (Prod.ext rfl (funext fun _ => h))
  refine ⟨fun hx => ⟨(b.subset 1 _ hx).1, (b.subset 1 _ hx).2 (0 : Fin 1),
    fun h => (congrArg (· ∈ b.U 1) (h0 h)).mp hx⟩, fun hx => ?_⟩
  by_cases h : x.2.2 = 0
  · exact (congrArg (· ∈ b.U 1) (h0 h)).mpr (hx.2.2 h)
  · exact b.generic 1 _ hx.1 fun _ => ⟨lt_of_le_of_ne hx.2.1.1 (Ne.symm h), hx.2.1.2⟩

/-- **Bundles over the 1-simplex are the bundles of framed maps.** -/
theorem bundle_gluing (hM : b.fibre 0 = M) (hD : b.fibre 1 = D) : (b.gluing hM hD).bundle = b := by
  have hU : ∀ j, (b.gluing hM hD).bundle.U j = b.U j := Fin.forall_fin_two.2
    ⟨Set.ext fun x => (Map.mem_bundle_zero _ x).trans
      ⟨fun hx => b.generic 0 x (hM ▸ hx) fun k => k.elim0, fun hx => hM ▸ (b.subset 0 x hx).1⟩,
    Set.ext fun x => (Map.mem_bundle_one _ x).trans ((b.mem_one_iff hM hD _).symm.trans
      (iff_of_eq (congrArg (fun u => (x.1, x.2.1, u) ∈ b.U 1) (const_apply_zero x.2.2))))⟩
  refine ext_of_mem (funext (Fin.forall_fin_two.2 ⟨hM.symm, hD.symm⟩)) (funext hU)
    fun i j hij x hx hi => ?_
  rcases hij.lt_or_eq with hlt | rfl
  · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
    obtain ⟨y, s, u⟩ := x
    obtain rfl : u = 0 := (const_apply_zero u).symm.trans (funext fun _ => hi.2 zero_lt_one)
    exact Map.bundle_link (b.gluing hM hD) (x := (y, s)) ((hU 1).le hx)
  · have h := SimplexBundle.refl _ i x hx
    have h' := b.refl i x ((hU i).le hx)
    exact ⟨h.1.trans h'.1.symm, funext fun t => (h.2 t).trans (h'.2 t).symm⟩

/-- The isomorphisms of two bundles commute with the link maps of the strata to themselves. -/
theorem link_refl_iso {n : ℕ} (b b' : SimplexBundle P n) {j : Fin (n + 1)}
    {k : (P.prod (cube j)).Space → Fin 3 → ℝ}
    {K : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    {x : (P.prod (cube j)).Space} (hx : x ∈ b.U j) (hk : (k x, x.2) ∈ b'.U j) :
    b'.link j j le_rfl (k x, x.2) = k (toLower le_rfl x (b.link j j le_rfl x)) ∧
      ∀ t, b'.frame j j le_rfl (k x, x.2) t * K x t =
        K (toLower le_rfl x (b.link j j le_rfl x)) t * b.frame j j le_rfl x t := by
  have h := b.refl j x hx
  have h' := b'.refl j _ hk
  have e : toLower le_rfl x (b.link j j le_rfl x) = x := Prod.ext h.1 rfl
  rw [e]
  exact ⟨h'.1, fun t => by rw [h.2, h'.2, one_mul, mul_one]⟩

end SimplexBundle

/-- The framed map of the bundle of a chain of framed maps. -/
theorem SimplexBundle.gluing_ofMaps {D : Fin 2 → Region P}
    {f : ∀ i j : Fin 2, i ≤ j → Map (D j) (D i)} {hid : ∀ i, f i i le_rfl = Map.id (D i)}
    {hcomp : ∀ i j k (h : i ≤ j) (h' : j ≤ k), (f j k h').comp (f i j h) = f i k (h.trans h')} :
    (ofMaps (n := 1) D f hid hcomp).gluing rfl rfl = f 0 1 (Fin.zero_le 1) := by
  have hU : ∀ x, x ∈ ((ofMaps (n := 1) D f hid hcomp).gluing rfl rfl).U ↔ x ∈ (f 0 1 _).U :=
    fun x => ⟨fun h => h.2.2 (0 : Fin 1) rfl, fun h => ⟨(f 0 1 _).subset h,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun k _ => by
        obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        exact h⟩⟩
  have h := fun (x : P.Space) hx => ofMaps_of_mem (hid := hid) (hcomp := hcomp) (Fin.zero_le 1)
    (x := (x.1, x.2, 0)) hx zero_mem_face
  exact Map.ext_of_mem (Set.ext hU) (fun x hx => (h x hx).1) fun x hx => congrFun (h x hx).2

/-- The framed map of the bundle of a framed map. -/
theorem Map.gluing_bundle (f : Map D M) : f.bundle.gluing rfl rfl = f :=
  SimplexBundle.gluing_ofMaps

/-- The bundles of framed maps pull back along smooth maps of the parameters. -/
theorem Map.pull_bundle (f : Map D M) {g : Q.Point → P.Point} (hg : IsSmooth g) :
    f.bundle.pull g hg = (f.pull g hg).bundle := by
  have h := (f.bundle.pull g hg).bundle_gluing (M := M.pull g) (D := D.pull g) rfl rfl
  have h' := congrArg (fun a => (Map.pull a g hg).bundle) f.gluing_bundle
  exact h.symm.trans h'

/-- The isomorphisms of a chain of bundles over the 1-simplex with fixed fibres are isomorphisms of
the bundles of the framed maps. -/
theorem BundleChain.IsRigid.isBundleChain {c : BundleChain P q 1} (hc : c.IsRigid)
    (hM : ∀ a, (c.bundle a).fibre 0 = M) (hD : ∀ a, (c.bundle a).fibre 1 = D) :
    IsBundleChain (fun a => (c.bundle a).gluing (hM a) (hD a))
      (fun a b x => c.iso a b 1 (x.1, x.2.1, fun _ => x.2.2))
      fun a b x => c.isoFrame a b 1 (x.1, x.2.1, fun _ => x.2.2) := by
  let g (s : (P.prod line).Point) : (P.prod (cube (1 : Fin 2))).Point := (s.1, fun _ => s.2)
  have hU : ∀ a x, (x.1, g x.2) ∈ (c.bundle a).U 1 ↔
      x ∈ (resolution D ((c.bundle a).gluing (hM a) (hD a)).U).space := fun a =>
    (c.bundle a).mem_one_iff (hM a) (hD a)
  have e : ∀ a, (resolved ((c.bundle a).fibre 1) ((c.bundle a).U 1)).pull g =
      resolution D ((c.bundle a).gluing (hM a) (hD a)).U := fun a =>
    Region.ext (Set.ext fun x => (and_iff_right_of_imp fun hx =>
      ((c.bundle a).subset 1 _ hx).1).trans (hU a x)) (hD a ▸ rfl) (hD a ▸ rfl)
  refine ⟨fun a b => ?_, fun a x hx => c.refl a 1 _ ((hU a x).2 hx),
    fun a b d x hx => c.trans a b d 1 _ ((hU a x).2 hx), fun a b x hx => hc.iso a b 1 x (hD a ▸ hx),
    fun a b x hx => ?_⟩
  · have h := Map.isFramedMap_pull ⟨_, _, _, c.isFramedMap a b 1⟩ (g := g)
      ((isSmooth_fst (Q := line)).prodMk (contDiff_pi.2 fun _ => contDiff_snd))
    rw [e a, e b] at h
    exact (congrArg (fun U => IsFramedMap _ _ U _ _) (Set.ext (hU a))).mp h
  · have h := c.link a b 0 1 (Fin.zero_le 1) _ hx zero_mem_face
    let y := (c.bundle a).link 0 1 (Fin.zero_le 1) (x.1, x.2, 0)
    have h' := hc.iso a b 0 (y, x.2) (((c.bundle a).gluing rfl rfl).isFramedMap.mapsTo x hx)
    have e : toLower (Fin.zero_le (1 : Fin 2)) (x.1, x.2, 0) y = (y, x.2, 1) :=
      Prod.ext rfl (Prod.ext rfl (funext fun k => k.elim0))
    rw [e, h'.1] at h
    exact ⟨h.1, fun t => (h.2 t).trans ((congrArg (· * _) (h'.2 t)).trans (one_mul _))⟩

variable {f : Fin (q + 1) → Map D M}
  {h : Fin (q + 1) → Fin (q + 1) → (P.prod line).Space → Fin 3 → ℝ}
  {H : Fin (q + 1) → Fin (q + 1) → (P.prod line).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- Functions on the spaces over the strata of the 1-simplex. -/
def onStrata {α : Type} (i₀ : (P.prod (cube 0)).Space → α) (i₁ : (P.prod line).Space → α) :
    ∀ j : Fin 2, (P.prod (cube j)).Space → α
  | 0 => i₀
  | 1 => fun x => i₁ (x.1, x.2.1, x.2.2 (0 : Fin 1))

/-- The isomorphisms of the bundles over the 1-simplex are framed maps. -/
theorem IsBundleChain.isFramedMap_onStrata (hc : IsBundleChain f h H) (a b : Fin (q + 1)) :
    ∀ j, IsFramedMap (resolved ((f a).bundle.fibre j) ((f a).bundle.U j))
      (resolved ((f b).bundle.fibre j) ((f b).bundle.U j)) ((f a).bundle.U j)
      (onStrata (Map.id (M.pull Prod.fst)).ψ (h a b) j)
      (onStrata (Map.id (M.pull Prod.fst)).frame (H a b) j) := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have e : ∀ a, resolved M ((f a).bundle.U 0) = M.pull Prod.fst := fun a =>
      Region.ext (inter_eq_left.2 fun x hx => ((f a).mem_bundle_zero x).2 hx) rfl rfl
    have h := (Map.id (P := P.prod (cube 0)) (M.pull Prod.fst)).isFramedMap
    refine (congrArg₂ (fun R K => IsFramedMap R K _ _ _) (e a) (e b)).mpr ?_
    exact (congrArg (fun U => IsFramedMap _ _ U _ _) (Set.ext (f a).mem_bundle_zero)).mpr h
  · let g (s : (P.prod (cube (1 : Fin 2))).Point) : (P.prod line).Point := (s.1, s.2 (0 : Fin 1))
    have h := Map.isFramedMap_pull ⟨_, _, _, hc.isFramedMap a b⟩ (g := g)
      ((isSmooth_fst (Q := cube 1)).prodMk ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd))
    have e : ∀ a, resolved D ((f a).bundle.U 1) = (resolution D (f a).U).pull g := fun a =>
      Region.ext (Set.ext fun x => (and_iff_right_of_imp fun hx => hx.1).trans
        ((f a).mem_bundle_one x)) rfl rfl
    refine (congrArg₂ (fun R K => IsFramedMap R K _ _ _) (e a) (e b)).mpr ?_
    exact (congrArg (fun U => IsFramedMap _ _ U _ _) (Set.ext (f a).mem_bundle_one)).mpr h

/-- The chain of bundles over the 1-simplex of a chain of isomorphisms of the bundles of framed
maps. -/
def IsBundleChain.chain (hc : IsBundleChain f h H) : BundleChain P q 1 :=
  have h0 : ∀ a, (f a).bundle.U 0 = (M.pull Prod.fst : Region (P.prod (cube 0))).space :=
    fun a => Set.ext (f a).mem_bundle_zero
  { bundle := fun a => (f a).bundle
    iso := fun a b => onStrata (Map.id (M.pull Prod.fst)).ψ (h a b)
    isoFrame := fun a b => onStrata (Map.id (M.pull Prod.fst)).frame (H a b)
    isFramedMap := hc.isFramedMap_onStrata
    refl := fun a => Fin.forall_fin_two.2
      ⟨fun x hx => ⟨Map.id_ψ ((h0 a).le hx), Map.id_frame ((h0 a).le hx)⟩,
        fun x hx => hc.refl a _ (((f a).mem_bundle_one x).1 hx)⟩
    trans := fun a b d => Fin.forall_fin_two.2 ⟨fun x hx =>
      have e : ((Map.id (M.pull Prod.fst)).ψ x, x.2) = x := Prod.ext (Map.id_ψ ((h0 a).le hx)) rfl
      ⟨congrArg (onStrata (Map.id (M.pull Prod.fst)).ψ (h b d) 0) e, fun t =>
        (congrArg₂ (· * ·) (congrArg (onStrata (Map.id (M.pull Prod.fst)).frame (H b d) 0 · t) e)
          (Map.id_frame ((h0 a).le hx) t)).trans (mul_one _)⟩,
        fun x hx => hc.trans a b d _ (((f a).mem_bundle_one x).1 hx)⟩
    link := fun a b i j hij x hx hi => by
      have hb := ((hc.isFramedMap_onStrata a b j).mapsTo x hx).2
      rcases hij.lt_or_eq with hlt | rfl
      · obtain ⟨rfl, rfl⟩ := (by decide : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1) i j hlt
        obtain ⟨y, s, u⟩ := x
        obtain rfl : u = 0 := (const_apply_zero u).symm.trans (funext fun _ => hi.2 zero_lt_one)
        have hU : (y, s) ∈ (f a).U := (((f a).mem_bundle_one _).1 hx).2.2 rfl
        have h₁ := (f a).bundle_link hU
        have h₂ := (f b).bundle_link (x := (h a b (y, s, 0), s))
          ((((f b).mem_bundle_one _).1 hb).2.2 rfl)
        have h₃ := hc.special a b _ hU
        have h₄ : toLower hij (y, s, 0) ((f a).ψ (y, s)) ∈ (f a).bundle.U 0 :=
          ((f a).mem_bundle_zero _).2 ((f a).isFramedMap.mapsTo _ hU)
        have h₅ := Map.id_ψ ((h0 a).le h₄)
        rw [h₁.1, h₁.2]
        exact ⟨(h₂.1.trans h₃.1).trans h₅.symm, fun t => (congrArg (· * _) (congrFun h₂.2 t)).trans
          ((h₃.2 t).trans ((congrArg (· * _) (Map.id_frame ((h0 a).le h₄) t)).trans
            (one_mul _)).symm)⟩
      · exact (f a).bundle.link_refl_iso _ hx hb }

/-- The chain of bundles is the identity over the vertices. -/
theorem IsBundleChain.isRigid_chain (hc : IsBundleChain f h H) : hc.chain.IsRigid where
  fibre _ _ := rfl
  iso a b := Fin.forall_fin_two.2
    ⟨fun x hx =>
      have h : (x.1, x.2, 1) ∈ (M.pull Prod.fst : Region (P.prod (cube 0))).space := hx
      ⟨Map.id_ψ h, Map.id_frame h⟩, fun x hx => hc.generic a b x hx⟩

/-- **Chains of bundles over the 1-simplex with fixed fibres are those of framed maps.** -/
theorem BundleChain.IsRigid.chain_isBundleChain {c : BundleChain P q 1} (hc : c.IsRigid)
    (hM : ∀ a, (c.bundle a).fibre 0 = M) (hD : ∀ a, (c.bundle a).fibre 1 = D) :
    (hc.isBundleChain hM hD).chain = c := by
  have hb : ∀ a, ((c.bundle a).gluing (hM a) (hD a)).bundle = c.bundle a := fun a =>
    (c.bundle a).bundle_gluing (hM a) (hD a)
  refine BundleChain.ext_of_mem (funext hb) fun a b => Fin.forall_fin_two.2
    ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, s, u⟩ := x
    obtain rfl : u = 1 := funext fun k => k.elim0
    have hx' := (Map.mem_bundle_zero _ _).1 hx
    have h := hc.iso a b 0 (y, s) (hM a ▸ hx')
    have h' : (y, s, 1) ∈ (M.pull Prod.fst : Region (P.prod (cube 0))).space := hx'
    exact ⟨(Map.id_ψ h').trans h.1.symm, funext fun t => (Map.id_frame h' t).trans (h.2 t).symm⟩
  · exact ⟨congrArg (fun u => c.iso a b 1 (x.1, x.2.1, u)) (const_apply_zero x.2.2),
      congrArg (fun u => c.isoFrame a b 1 (x.1, x.2.1, u)) (const_apply_zero x.2.2)⟩

/-- Chains of isomorphisms of the bundles of framed maps pull back along smooth maps of the
parameters. -/
theorem IsBundleChain.chain_pull (hc : IsBundleChain f h H) {g : Q.Point → P.Point}
    (hg : IsSmooth g) : hc.chain.pull g hg = (hc.pull hg).chain := by
  refine BundleChain.ext (funext fun a => (f a).pull_bundle hg) ?_ ?_ <;>
    exact funext fun a => funext fun b => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

section Congruence

variable {D' M' : Region P} {f' : Fin (q + 1) → Map D' M'}
  {h' : Fin (q + 1) → Fin (q + 1) → (P.prod line).Space → Fin 3 → ℝ}
  {H' : Fin (q + 1) → Fin (q + 1) → (P.prod line).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- Chains of isomorphisms of the bundles of framed maps with the same data. -/
theorem IsBundleChain.chain_congr (hc : IsBundleChain f h H) (hc' : IsBundleChain f' h' H')
    (hD : D = D') (hM : M = M') (hU : ∀ i, (f i).U = (f' i).U) (hψ : ∀ i, (f i).ψ = (f' i).ψ)
    (hF : ∀ i, (f i).frame = (f' i).frame) (hh : h = h') (hH : H = H') : hc.chain = hc'.chain := by
  subst hD hM hh hH
  obtain rfl : f = f' := funext fun i => Map.ext (hU i) (hψ i) (hF i)
  rfl

/-- Chains of isomorphisms of the bundles of framed maps are determined by their chains of bundles
over the 1-simplex. -/
theorem IsBundleChain.eq_of_chain_eq {f f' : Fin (q + 1) → Map D M} (hc : IsBundleChain f h H)
    (hc' : IsBundleChain f' h' H') (e : hc.chain = hc'.chain) : f = f' ∧ h = h' ∧ H = H' := by
  refine ⟨funext fun a => ?_, ?_, ?_⟩
  · have hb : (f a).bundle = (f' a).bundle := congrArg (fun c => c.bundle a) e
    have h : ∀ {b b' : SimplexBundle P 1} (e : b = b') (hM : b.fibre 0 = M) (hD : b.fibre 1 = D),
      b.gluing hM hD = b'.gluing (e ▸ hM) (e ▸ hD) := by
      rintro b _ rfl _ _
      rfl
    exact (f a).gluing_bundle.symm.trans ((h hb rfl rfl).trans (f' a).gluing_bundle)
  · exact funext fun a => funext fun b => funext fun x =>
      congrArg (fun c => c.iso a b 1 (x.1, x.2.1, fun _ => x.2.2)) e
  · exact funext fun a => funext fun b => funext fun x =>
      congrArg (fun c => c.isoFrame a b 1 (x.1, x.2.1, fun _ => x.2.2)) e

end Congruence

end HigherFusion.Region

end
