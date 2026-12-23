import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Box
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Invertible

/-!
# Frames given by one section

A section `g` of a module on `X × S` over the preimage of an open `W` of the base is a frame of
ranks `1` and `0`. If `g` generates the module, then whether the frame resolves the cohomology does
not depend on the module. Where such frames do resolve, the determinant of cohomology of the inverse
image of a line bundle of the base is that line bundle.

## Main statements

* `FurtherNotions.isQuasiIso_lineFrame_of_isGenerator`.
* `FurtherNotions.nonempty_detCohomology_pullback_iso`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Matrix
open AlgebraicGeometry AlgebraicGeometry.DetCohomology _root_.DetCohomology
open AlgebraicGeometry.Scheme.Modules (IsGenerator)

namespace FurtherNotions

section SectionIso

variable {Y : Scheme.{u}}

/-- Isomorphisms of the sections of two modules over the opens inside `A`, compatible with
restriction. -/
structure SectionIso (M M' : Y.Modules) (A : Y.Opens) where
  /-- The isomorphism over an open inside `A`. -/
  equiv : ∀ B, B ≤ A → (Γ(M, B) ≃+ Γ(M', B))
  map_smul : ∀ B h (r : Γ(Y, B)) m, equiv B h (r • m) = r • equiv B h m
  map_res : ∀ B B' h (h' : B' ≤ B) m,
    equiv B' (h'.trans h) (M.res h' m) = M'.res h' (equiv B h m)

/-- Two generators over one open give isomorphisms of sections that match them. -/
def SectionIso.ofGenerators {M M' : Y.Modules} {A : Y.Opens} {g : Γ(M, A)} {g' : Γ(M', A)}
    (hg : IsGenerator M g) (hg' : IsGenerator M' g') : SectionIso M M' A where
  equiv B h :=
    { toEquiv := (Equiv.ofBijective _ (hg B h)).symm.trans (Equiv.ofBijective _ (hg' B h))
      map_add' := fun m n => by
        obtain ⟨r, rfl⟩ := (hg B h).2 m
        obtain ⟨s, rfl⟩ := (hg B h).2 n
        have e : ∀ t : Γ(Y, B), (Equiv.ofBijective _ (hg B h)).symm (t • M.res h g) = t :=
          fun t => (Equiv.ofBijective _ (hg B h)).symm_apply_apply t
        simp only [Equiv.toFun_as_coe, Equiv.trans_apply, ← add_smul, e, Equiv.ofBijective_apply] }
  map_smul B h r m := by
    obtain ⟨s, rfl⟩ := (hg B h).2 m
    have e : ∀ t : Γ(Y, B), (Equiv.ofBijective _ (hg B h)).symm (t • M.res h g) = t :=
      fun t => (Equiv.ofBijective _ (hg B h)).symm_apply_apply t
    change (Equiv.ofBijective _ (hg' B h)) ((Equiv.ofBijective _ (hg B h)).symm _) =
      r • (Equiv.ofBijective _ (hg' B h)) ((Equiv.ofBijective _ (hg B h)).symm _)
    dsimp only
    rw [← mul_smul, e, e, Equiv.ofBijective_apply, Equiv.ofBijective_apply, mul_smul]
  map_res B B' h h' m := by
    obtain ⟨s, rfl⟩ := (hg B h).2 m
    have e : ∀ (B : Y.Opens) (h : B ≤ A) (t : Γ(Y, B)),
        (Equiv.ofBijective _ (hg B h)).symm (t • M.res h g) = t :=
      fun B h t => (Equiv.ofBijective _ (hg B h)).symm_apply_apply t
    change (Equiv.ofBijective _ (hg' B' _)) ((Equiv.ofBijective _ (hg B' _)).symm _) =
      M'.res h' ((Equiv.ofBijective _ (hg' B h)) ((Equiv.ofBijective _ (hg B h)).symm _))
    dsimp only
    rw [Scheme.Modules.res_smul, Scheme.Modules.res_res, e, e, Equiv.ofBijective_apply,
      Equiv.ofBijective_apply, Scheme.Modules.res_smul, Scheme.Modules.res_res]

end SectionIso

section Transport

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {M M' : (Total f S).Modules} {W : S.left.Opens}
  (τ : SectionIso M M' (pullback.snd f S.hom ⁻¹ᵁ W))

namespace SectionIso

/-- The inverse isomorphisms. -/
def symm {Y : Scheme.{u}} {M M' : Y.Modules} {A : Y.Opens} (τ : SectionIso M M' A) :
    SectionIso M' M A where
  equiv B h := (τ.equiv B h).symm
  map_smul B h r m := (τ.equiv B h).injective (by
    rw [τ.map_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
  map_res B B' h h' m := (τ.equiv B' _).injective (by
    rw [τ.map_res, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])

/-- The image of a cochain of degree `0`. -/
def cochain₀ (c : Cochain₀ M W) : Cochain₀ M' W := fun U => τ.equiv _ (box_le_preimage U.1 W) (c U)

/-- The image of a cochain of degree `1`. -/
def cochain₁ (c : Cochain₁ M W) : Cochain₁ M' W :=
  fun U U' => τ.equiv _ (box_le_preimage (U.1 ⊓ U'.1) W) (c U U')

/-- A cochain of degree `0` that is carried back and then forth is unchanged. -/
theorem cochain₀_symm (c : Cochain₀ M' W) : τ.cochain₀ (τ.symm.cochain₀ c) = c :=
  funext fun _ => AddEquiv.apply_symm_apply _ _

/-- A cochain of degree `1` that is carried back and then forth is unchanged. -/
theorem cochain₁_symm (c : Cochain₁ M' W) : τ.cochain₁ (τ.symm.cochain₁ c) = c :=
  funext₂ fun _ _ => AddEquiv.apply_symm_apply _ _

/-- The image of a sum of cochains of degree `1` is the sum of the images. -/
theorem cochain₁_add (c c' : Cochain₁ M W) : τ.cochain₁ (c + c') = τ.cochain₁ c + τ.cochain₁ c' :=
  funext₂ fun _ _ => map_add _ _ _

/-- The image of the differential of a cochain is the differential of its image. -/
theorem cochain₁_differential (c : Cochain₀ M W) :
    τ.cochain₁ (differential c) = differential (τ.cochain₀ c) := by
  funext U U'
  refine (map_sub _ _ _).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact τ.map_res _ _ (box_le_preimage U'.1 W) (box_mono inf_le_right le_rfl) (c U')
  · exact τ.map_res _ _ (box_le_preimage U.1 W) (box_mono inf_le_left le_rfl) (c U)

/-- The image of a linear combination of cochains of degree `0` is the combination of the images
with the same coefficients. -/
theorem cochain₀_combination₀ {n : ℕ} (e : Fin n → Cochain₀ M W) (x : Fin n → Γ(S.left, W)) :
    τ.cochain₀ (combination₀ e x) = combination₀ (fun i => τ.cochain₀ (e i)) x := by
  funext U
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact τ.map_smul _ _ _ _

/-- The image of a linear combination of cochains of degree `1` is the combination of the images
with the same coefficients. -/
theorem cochain₁_combination₁ {n : ℕ} (e : Fin n → Cochain₁ M W) (x : Fin n → Γ(S.left, W)) :
    τ.cochain₁ (combination₁ e x) = combination₁ (fun i => τ.cochain₁ (e i)) x := by
  funext U U'
  refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact τ.map_smul _ _ _ _

/-- The image of a cocycle is a cocycle. -/
theorem isCocycle {s : Cochain₁ M W} (hs : IsCocycle s) : IsCocycle (τ.cochain₁ s) := by
  intro U U' U''
  refine (τ.map_res _ _ (box_le_preimage (U.1 ⊓ U''.1) W) _ (s U U'')).symm.trans ?_
  refine (congrArg (τ.equiv _ _) (hs U U' U'')).trans ((map_add _ _ _).trans ?_)
  exact congrArg₂ (· + ·) (τ.map_res _ _ (box_le_preimage (U.1 ⊓ U'.1) W) _ (s U U'))
    (τ.map_res _ _ (box_le_preimage (U'.1 ⊓ U''.1) W) _ (s U' U''))

/-- The image of a frame. -/
def frame (a : Frame M W) : Frame M' W :=
  ⟨a.rank₀, a.rank₁, a.d, fun i => τ.cochain₀ (a.gen₀ i), fun i => τ.cochain₁ (a.gen₁ i)⟩

/-- Isomorphisms of sections preserve quasi-isomorphisms to the Čech complex. -/
theorem isQuasiIso {a : Frame M W} (ha : a.IsQuasiIso) : (τ.frame a).IsQuasiIso where
  cocycle j := τ.isCocycle (ha.cocycle j)
  comm i := (τ.cochain₁_differential (a.gen₀ i)).symm.trans
    ((congrArg τ.cochain₁ (ha.comm i)).trans (τ.cochain₁_combination₁ _ _))
  injective₀ x hx h := ha.injective₀ x hx <| by
    have h' := congrArg τ.symm.cochain₀ ((τ.cochain₀_combination₀ a.gen₀ x).trans h)
    exact ((τ.symm.cochain₀_symm _).symm.trans h').trans (funext fun _ => map_zero _)
  surjective₀ c hc := by
    obtain ⟨x, hx, hxc⟩ := ha.surjective₀ (τ.symm.cochain₀ c) (by
      rw [← cochain₁_differential, hc]
      exact funext₂ fun _ _ => map_zero _)
    exact ⟨x, hx, (τ.cochain₀_combination₀ a.gen₀ x).symm.trans
      ((congrArg τ.cochain₀ hxc).trans (τ.cochain₀_symm c))⟩
  injective₁ y c h := ha.injective₁ y (τ.symm.cochain₀ c) <| by
    rw [← cochain₁_differential, ← h]
    exact ((congrArg τ.symm.cochain₁ (τ.cochain₁_combination₁ a.gen₁ y).symm).trans
      (τ.symm.cochain₁_symm _)).symm
  surjective₁ s hs := by
    obtain ⟨y, c, hy⟩ := ha.surjective₁ _ (τ.symm.isCocycle hs)
    refine ⟨y, τ.cochain₀ c, ?_⟩
    refine (τ.cochain₁_symm s).symm.trans ((congrArg τ.cochain₁ hy).trans ?_)
    exact (τ.cochain₁_add _ _).trans (congrArg₂ (· + ·) (τ.cochain₁_combination₁ a.gen₁ y)
      (τ.cochain₁_differential c))

end SectionIso

end Transport

section Line

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S : Over (Spec (.of k))} {M M' : (Total f S).Modules} {W : S.left.Opens}

/-- The frame of rank one in degree `0` of a section over the preimage of an open of the base. -/
def lineFrame (g : Γ(M, pullback.snd f S.hom ⁻¹ᵁ W)) : Frame M W where
  rank₀ := 1
  rank₁ := 0
  d := 0
  gen₀ _ U := M.res (box_le_preimage U.1 W) g
  gen₁ := Fin.elim0

/-- The frame of a section restricts to the frame of its restriction. -/
theorem lineFrame_restrict (g : Γ(M, pullback.snd f S.hom ⁻¹ᵁ W)) {W' : S.left.Opens}
    (h : W' ≤ W) :
    (lineFrame g).restrict h = lineFrame (M.res ((pullback.snd f S.hom).preimage_mono h) g) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun j => j.elim0)) ?_
    (heq_of_eq (funext fun j => j.elim0))
  refine heq_of_eq (funext fun j => funext fun U => ?_)
  exact (Scheme.Modules.res_res (M := M) (box_le_preimage U.1 W) (box_mono le_rfl h) g).trans
    (Scheme.Modules.res_res (M := M) _ (box_le_preimage U.1 W') g).symm

/-- The isomorphisms given by two generators send the restrictions of the first generator to those
of the second. -/
theorem SectionIso.ofGenerators_apply {Y : Scheme.{u}} {M M' : Y.Modules} {A : Y.Opens}
    {g : Γ(M, A)} {g' : Γ(M', A)} (hg : IsGenerator M g) (hg' : IsGenerator M' g') {B : Y.Opens}
    (h : B ≤ A) : (SectionIso.ofGenerators hg hg').equiv B h (M.res h g) = M'.res h g' := by
  have e : (Equiv.ofBijective _ (hg B h)).symm ((1 : Γ(Y, B)) • M.res h g) = 1 :=
    (Equiv.ofBijective _ (hg B h)).symm_apply_apply 1
  change (Equiv.ofBijective _ (hg' B h)) ((Equiv.ofBijective _ (hg B h)).symm _) = _
  rw [one_smul] at e
  rw [e, Equiv.ofBijective_apply, one_smul]

/-- Whether the frame of a generator is a resolution does not depend on the module. -/
theorem isQuasiIso_lineFrame_of_isGenerator {g : Γ(M, pullback.snd f S.hom ⁻¹ᵁ W)}
    {g' : Γ(M', pullback.snd f S.hom ⁻¹ᵁ W)} (hg : IsGenerator M g) (hg' : IsGenerator M' g')
    (h : (lineFrame g).IsQuasiIso) : (lineFrame g').IsQuasiIso := by
  have h' := (SectionIso.ofGenerators hg hg').isQuasiIso h
  refine (congrArg Frame.IsQuasiIso ?_).mp h'
  refine Frame.ext rfl rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq (funext fun j => j.elim0))
  exact funext fun j => funext fun U => SectionIso.ofGenerators_apply hg hg' _

/-- The frames of two sections that differ by a function on the base. -/
theorem isTransition_lineFrame {g g' : Γ(M, pullback.snd f S.hom ⁻¹ᵁ W)} {r : Γ(S.left, W)}
    (hr : IsUnit r) (h : g' = (pullback.snd f S.hom).app W r • g) :
    IsTransition (lineFrame g') (lineFrame g) r := by
  refine ⟨fun _ _ => r, 0, Fin.elim0, ⟨Matrix.ext fun j => j.elim0, fun j => funext fun U => ?_,
    fun j => j.elim0⟩, ?_⟩
  · refine (Fin.sum_univ_one _).trans (Eq.trans ?_ (add_zero _).symm)
    refine Eq.trans ?_ (congrArg (M.res (box_le_preimage U.1 W)) h).symm
    rw [Scheme.Modules.res_smul]
    rfl
  · refine ⟨Matrix.ext fun j => j.elim0, rfl, 0, 0, Matrix.ext fun j => j.elim0, hr, ?_⟩
    change r = (-1) ^ (0 * _) * (coneBlock (m₀ := 1) (n₀ := 1) (n₁ := 0) (m₁ := 0)
      (fun _ _ => r) 0 0 0 rfl).det
    rw [zero_mul, pow_zero, one_mul]
    exact (Matrix.det_fin_one (coneBlock (m₀ := 1) (n₀ := 1) (n₁ := 0) (m₁ := 0)
      (fun _ _ => r) 0 0 0 rfl)).symm

end Line

section Base

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {S S' : Over (Spec (.of k))} {M : (Total f S).Modules} {W : S.left.Opens}

/-- The preimage of an open under the change of base. -/
theorem preimage_snd_le_preimage_totalMap (φ : S' ⟶ S) {W' : S'.left.Opens}
    (h : W' ≤ φ.left ⁻¹ᵁ W) :
    pullback.snd f S'.hom ⁻¹ᵁ W' ≤ totalMap f φ ⁻¹ᵁ (pullback.snd f S.hom ⁻¹ᵁ W) := by
  rw [← Scheme.Hom.comp_preimage, (isPullback_totalMap φ).w, Scheme.Hom.comp_preimage]
  exact (pullback.snd f S'.hom).preimage_mono h

/-- The frame of a section pulls back to the frame of the pulled back section. -/
theorem lineFrame_pullback (φ : S' ⟶ S) (g : Γ(M, pullback.snd f S.hom ⁻¹ᵁ W))
    {W' : S'.left.Opens} (h : W' ≤ φ.left ⁻¹ᵁ W) :
    (lineFrame g).pullback φ h = lineFrame (Scheme.Modules.pullbackSectionHom (totalMap f φ) M
      (preimage_snd_le_preimage_totalMap φ h) g) := by
  refine Frame.ext rfl rfl (heq_of_eq (Matrix.ext fun j => j.elim0)) ?_
    (heq_of_eq (funext fun j => j.elim0))
  refine heq_of_eq (funext fun j => funext fun U => ?_)
  exact (Scheme.Modules.pullbackSection_res M (box_le_preimage_totalMap φ U.1 h)
    (box_le_preimage U.1 W) g).trans (Scheme.Modules.res_pullbackSection M
      (preimage_snd_le_preimage_totalMap φ h) (box_le_preimage U.1 W') g).symm

/-- Over the empty open every frame is a resolution. -/
theorem isQuasiIso_bot (hW : W = ⊥) (a : Frame M W) : a.IsQuasiIso := by
  subst hW
  have : Subsingleton Γ(S.left, (⊥ : S.left.Opens)) := inferInstance
  have hsub : ∀ U : X.Opens, Subsingleton Γ(M, box f S U ⊥) := fun U => by
    rw [show box f S U ⊥ = ⊥ from bot_unique fun x hx => hx.2.elim]
    exact Module.subsingleton Γ(Total f S, (⊥ : (Total f S).Opens)) _
  exact ⟨fun j U U' U'' => (hsub _).elim _ _, fun i => funext₂ fun U U' => (hsub _).elim _ _,
    fun x _ _ => Subsingleton.elim _ _,
    fun c _ => ⟨0, Subsingleton.elim _ _, funext fun U => (hsub _).elim _ _⟩,
    fun y _ _ => ⟨0, Subsingleton.elim _ _⟩,
    fun σ _ => ⟨0, 0, funext₂ fun U U' => (hsub _).elim _ _⟩⟩

/-- The determinant of cohomology of the inverse image of a line bundle on the base is that line
bundle, if the inverse images of its generators resolve the cohomology. -/
theorem nonempty_detCohomology_pullback_iso {N : S.left.Modules} (hN : N.IsInvertible)
    (h : ∀ (V : S.left.affineOpens) (e : Γ(N, V.1)), IsGenerator N e →
      (lineFrame (Scheme.Modules.pullbackSectionHom (pullback.snd f S.hom) N le_rfl
        e)).IsQuasiIso) :
    Nonempty (detCohomology f S
      ((Scheme.Modules.pullback (pullback.snd f S.hom)).obj N) ≅ N) := by
  have h' : ∀ x : S.left, ∃ (V : S.left.affineOpens) (_ : x ∈ V.1) (e : Γ(N, V.1)),
      IsGenerator N e := fun x => by
    obtain ⟨O, hxO, e, he⟩ := hN.exists_isGenerator x
    obtain ⟨W, hW, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hxO
    exact ⟨⟨W, hW⟩, hxW, _, he.res hWO⟩
  choose V hxV e he using h'
  have hres : ∀ {V W : S.left.Opens} (h : W ≤ V) (e : Γ(N, V)),
      (lineFrame (Scheme.Modules.pullbackSectionHom (pullback.snd f S.hom) N le_rfl e)).restrict h =
        lineFrame (Scheme.Modules.pullbackSectionHom (pullback.snd f S.hom) N le_rfl
          (N.res h e)) := fun h e => by
    rw [lineFrame_restrict, Scheme.Modules.res_pullbackSection, Scheme.Modules.pullbackSection_res]
  let b : ∀ x, Resolution ((Scheme.Modules.pullback (pullback.snd f S.hom)).obj N) (V x) :=
    fun x => ⟨lineFrame (Scheme.Modules.pullbackSectionHom (pullback.snd f S.hom) N le_rfl (e x)),
      fun W hW => by
        rw [hres]
        exact h W _ ((he x).res hW)⟩
  refine ⟨(Scheme.Modules.existsUnique_iso_of_generators
    (M := detCohomology f S ((Scheme.Modules.pullback (pullback.snd f S.hom)).obj N)) (N := N)
    (V := fun x => (V x).1) (e := fun x => generator (b x) le_rfl) (e' := e)
    (top_unique fun x _ => Opens.mem_iSup.2 ⟨x, hxV x⟩)
    (fun x => isGenerator_generator (b x)) he ?_).exists.choose⟩
  intro x y z hz
  obtain ⟨W', hW', hzW', hle⟩ := Opens.isBasis_iff_nbhd.1 S.left.isBasis_affineOpens hz
  have hx : W' ≤ (V x).1 := hle.trans inf_le_left
  have hy : W' ≤ (V y).1 := hle.trans inf_le_right
  obtain ⟨c, hc⟩ := (he y W' hy).2 (N.res hx (e x))
  obtain ⟨d, hd⟩ := (he x W' hx).2 (N.res hy (e y))
  dsimp only at hc hd
  have hcd : d * c = 1 := (he y W' hy).1 (by
    simp only [one_smul, mul_smul, hc, hd])
  refine ⟨W', hle, c, hzW', Subtype.ext (funext₂ fun p a => ?_), hc.symm⟩
  change transition ((b x).restrict (p.2.trans hx)).res a.res =
    resFun p.2 c * transition ((b y).restrict (p.2.trans hy)).res a.res
  rw [← transition_mul ((b y).restrict (p.2.trans hy)).res
    ((b x).restrict (p.2.trans hx)).res a.res,
    ← mul_assoc]
  refine (congrArg (· * transition ((b x).restrict (p.2.trans hx)).res a.res) ?_).trans
    (one_mul _) |>.symm
  rw [← eq_transition_of_isTransition ((b y).restrict (p.2.trans hy)).isQuasiIso_self
    ((b x).restrict (p.2.trans hx)).isQuasiIso_self (δ := resFun p.2 d) ?_,
    ← map_mul, mul_comm c d, hcd, map_one]
  change IsTransition ((b y).toFrame.restrict (p.2.trans hy))
    ((b x).toFrame.restrict (p.2.trans hx)) _
  rw [hres, hres]
  refine isTransition_lineFrame ((IsUnit.of_mul_eq_one _ hcd).map _) ?_
  rw [← Scheme.Modules.res_res (M := N) hy p.2, ← hd, Scheme.Modules.res_smul,
    Scheme.Modules.res_res, Scheme.Modules.pullbackSection_smul, Scheme.Hom.appLE_eq_app]

end Base

end FurtherNotions
