import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.LanglandsTheory.Hecke.DiscLattices
import Canon.Lemmas.LanglandsTheory.Hecke.PartialAgreement

/-!
# The lattice of a torsor on a disc with a frame on the punctured disc

Let a torsor on a scheme be described over the disc of the parameters by an affine torsor `T`.  A
torsor on the disc of an algebra under them, with a torsor on the punctured disc that maps to both,
has a lattice in `T` on the punctured disc.  It is natural, determines the torsor, every lattice is
one, and inclusions up to powers of an ideal are maps on the disc off its zeros.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.frameBase`, `LanglandsTheory.Hecke.frameHom`: the disc of the parameters and
  the functions on its torsor, over an algebra.
* `LanglandsTheory.Hecke.IsTorsorLattice`: the lattice of a torsor with a frame.

## Main results

* `LanglandsTheory.Hecke.exists_isTorsorLattice`, `LanglandsTheory.Hecke.IsTorsorLattice.unique`
* `LanglandsTheory.Hecke.IsTorsorLattice.push`, `LanglandsTheory.Hecke.IsTorsorLattice.exists_hom`
* `LanglandsTheory.Hecke.IsTorsorLattice.exists_pow_smul_le`
* `LanglandsTheory.Hecke.IsTorsorLattice.exists_restrict`
* `LanglandsTheory.Hecke.exists_torsor_of_isDiskLattice`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] {A' : Type u} [CommRing A'] [Algebra k A']
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}

/-- The punctured disc over an algebra in the disc of the parameters. -/
abbrev frameBase (f : R →ₐ[k] A) : discRing x →ₐ[k] puncturedRing (paramTuple x f) :=
  (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f))).comp
    (toDisc f)

variable (T : AffineTorsor k H (discRing x))

/-- The torsor on the punctured disc over an algebra in that of the parameters. -/
abbrev frameHom (f : R →ₐ[k] A) : AffineTorsor.Hom (frameBase (x := x) f) T (diskPunctured T f) :=
  (diskRestrict T f).comp (toDiskTorsor T f) fun _ => rfl

/-- Changes of parameters respect the maps to the torsor over the parameters. -/
theorem diskPuncturedChange_frameHom {f : R →ₐ[k] A} {f' : R →ₐ[k] A'} {g : A →ₐ[k] A'}
    (hg : g.comp f = f') (a : T.A) :
    (diskPuncturedChange T hg).toAlgHom ((frameHom T f).toAlgHom a) = (frameHom T f').toAlgHom a :=
  (diskPuncturedChange_comm T hg _).symm.trans
    (congrArg (diskRestrict T f').toAlgHom (diskChange_apply T hg a))

variable {T}
variable {Y₀ Y YK : Over (Spec (CommRingCat.of k))}
  {P₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y₀}
  {j₀ : (Spec (.of (discRing x))).asOver (Spec (.of k)) ⟶ Y₀}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
  {PK : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) YK}
  {ι : YK ⟶ Y} {δ : YK ⟶ Y₀} {f : R →ₐ[k] A}
  (r₀ : AffineRestriction P₀ j₀)
  {j : (Spec (.of (discRing (paramTuple x f)))).asOver (Spec (.of k)) ⟶ Y}
  {jK : (Spec (.of (puncturedRing (paramTuple x f)))).asOver (Spec (.of k)) ⟶ YK}
  (hδ : algHomEquivSpec (frameBase (x := x) f) ≫ j₀ = jK ≫ δ)
  (e : MapOver δ PK P₀)

/-- The frame: the torsor of the parameters on the punctured disc, as a torsor over it. -/
def framePoint : (Spec (.of (diskPunctured r₀.torsor f).A)).asOver (Spec (.of k)) ⟶ PK.tot :=
  e.isPullback.lift (algHomEquivSpec (frameHom r₀.torsor f).toAlgHom ≫ r₀.point)
    (algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f))
      (diskPunctured r₀.torsor f).A) ≫ jK)
    (by
      rw [Category.assoc, r₀.point_proj, ← Category.assoc, ← algHomEquivSpec_comp, Category.assoc,
        ← hδ, ← Category.assoc, ← algHomEquivSpec_comp]
      exact congrArg (fun m => algHomEquivSpec m ≫ j₀)
        (AlgHom.ext fun b => (frameHom r₀.torsor f).map_algebraMap b))

/-- The frame lies over the torsor of the parameters. -/
theorem framePoint_hom : framePoint r₀ hδ e ≫ e.hom =
    algHomEquivSpec (frameHom r₀.torsor f).toAlgHom ≫ r₀.point :=
  IsPullback.lift_fst ..

/-- The frame lies over the punctured disc. -/
theorem framePoint_proj : framePoint r₀ hδ e ≫ PK.proj =
    algHomEquivSpec (IsScalarTower.toAlgHom k (puncturedRing (paramTuple x f))
      (diskPunctured r₀.torsor f).A) ≫ jK :=
  IsPullback.lift_snd ..

/-- **The frame is a restriction of the torsor on the punctured disc.** -/
theorem exists_frame [IsIso jK] :
    IsIso (framePoint r₀ hδ e) ∧ ∀ rK : AffineRestriction PK jK,
      ∃ G : AffineTorsor.Hom (AlgHom.id k (puncturedRing (paramTuple x f)))
          (diskPunctured r₀.torsor f) rK.torsor,
        algHomEquivSpec G.toAlgHom ≫ framePoint r₀ hδ e = rK.point := by
  have key : ∀ rK : AffineRestriction PK jK,
      ∃ G : AffineTorsor.Hom (AlgHom.id k (puncturedRing (paramTuple x f)))
          (diskPunctured r₀.torsor f) rK.torsor,
        algHomEquivSpec G.toAlgHom ≫ framePoint r₀ hδ e = rK.point := fun rK => by
    obtain ⟨u, hu⟩ := r₀.exists_hom rK e hδ
    obtain ⟨v, hv, -⟩ := (toDiskTorsor r₀.torsor f).existsUnique_extend
      (χ := IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))
      (fun _ => rfl) u
    obtain ⟨G, hG, -⟩ := (diskRestrict r₀.torsor f).existsUnique_extend
      (χ := AlgHom.id k (puncturedRing (paramTuple x f))) (fun _ => rfl) v
    refine ⟨G, e.isPullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, framePoint_hom, ← Category.assoc, ← algHomEquivSpec_comp, ← hu]
      refine congrArg (fun m => algHomEquivSpec m ≫ r₀.point) (AlgHom.ext fun a => ?_)
      exact (DFunLike.congr_fun hG _).trans (DFunLike.congr_fun hv a)
    · rw [Category.assoc, framePoint_proj, ← Category.assoc, ← algHomEquivSpec_comp,
        rK.point_proj]
      exact congrArg (fun m => algHomEquivSpec m ≫ jK)
        (AlgHom.ext fun b => G.map_algebraMap b)
  refine ⟨?_, key⟩
  obtain ⟨rK⟩ := exists_affineRestriction PK jK
  obtain ⟨G, hG⟩ := key rK
  have := rK.isIso_point
  have hb : Function.Bijective G.toAlgHom := G.bijective fun _ => rfl
  let E := AlgEquiv.ofBijective G.toAlgHom hb
  have : IsIso (algHomEquivSpec G.toAlgHom) := by
    refine ⟨algHomEquivSpec E.symm.toAlgHom, ?_, ?_⟩ <;>
      rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    · exact congrArg _ (AlgHom.ext fun a => E.apply_symm_apply a)
    · exact congrArg _ (AlgHom.ext fun a => E.symm_apply_apply a)
  exact IsIso.of_isIso_fac_left hG

variable {n : ℕ} (c : Fin n → Fin n → H) (q : MapOver ι PK Q)

/-- **The lattice of a torsor on the disc with a frame on the punctured disc**: the sections of the
modification which it is of the torsor of the parameters. -/
def IsTorsorLattice (j : (Spec (.of (discRing (paramTuple x f)))).asOver (Spec (.of k)) ⟶ Y)
    (Λ : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)) : Prop :=
  ∃ (r : AffineRestriction Q j) (g : AffineTorsor.Hom
      (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) (puncturedRing (paramTuple x f)))
      r.torsor (diskPunctured r₀.torsor f)),
    algHomEquivSpec g.toAlgHom ≫ r.point = framePoint r₀ hδ e ≫ q.hom ∧ g.rowsImage c = Λ

variable {r₀ hδ e c q}

theorem IsTorsorLattice.isDiskLattice
    {Λ : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)}
    (h : IsTorsorLattice r₀ hδ e c q j Λ) : IsDiskLattice r₀.torsor c Λ := by
  obtain ⟨r, g, -, rfl⟩ := h
  exact ⟨_, g, rfl⟩

variable (r₀ hδ e c q)

/-- Every torsor with a frame has a lattice. -/
theorem exists_isTorsorLattice [IsIso jK]
    (hι : algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) ≫ j = jK ≫ ι) :
    ∃ Λ, IsTorsorLattice r₀ hδ e c q j Λ := by
  obtain ⟨r⟩ := exists_affineRestriction Q j
  obtain ⟨rK⟩ := exists_affineRestriction PK jK
  obtain ⟨G, hG⟩ := (exists_frame r₀ hδ e).2 rK
  obtain ⟨v, hv⟩ := r.exists_hom rK q hι
  have hid : ∀ b : puncturedRing (paramTuple x f), AlgHom.id k _ b = b := fun _ => rfl
  refine ⟨_, r, (G.inv hid).comp v fun _ => rfl, ?_, rfl⟩
  show algHomEquivSpec ((G.inv hid).toAlgHom.comp v.toAlgHom) ≫ r.point = _
  rw [algHomEquivSpec_comp, Category.assoc, hv, ← hG, ← Category.assoc, ← Category.assoc,
    ← algHomEquivSpec_comp]
  refine congrArg (· ≫ q.hom) ((congrArg (fun m => algHomEquivSpec m ≫ _) ?_).trans
    ((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)))
  exact AlgHom.ext fun a => AffineTorsor.Hom.inv_apply_apply hid G a

variable {r₀ hδ e c q}

section Push

variable {f' : R →ₐ[k] A'} {g : A →ₐ[k] A'} (hg : g.comp f = f')
  {Y' YK' : Over (Spec (CommRingCat.of k))}
  {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {PK' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) YK'}
  {ι' : YK' ⟶ Y'} {δ' : YK' ⟶ Y₀} {y : Y' ⟶ Y} {yK : YK' ⟶ YK}
  {j' : (Spec (.of (discRing (paramTuple x f')))).asOver (Spec (.of k)) ⟶ Y'}
  {jK' : (Spec (.of (puncturedRing (paramTuple x f')))).asOver (Spec (.of k)) ⟶ YK'}
  {hδ' : algHomEquivSpec (frameBase (x := x) f') ≫ j₀ = jK' ≫ δ'}
  {e' : MapOver δ' PK' P₀} {q' : MapOver ι' PK' Q'}

/-- The frames are compatible. -/
theorem framePoint_comp (hyK : algHomEquivSpec (puncturedHom (paramTuple_comp hg)) ≫ jK = jK' ≫ yK)
    (aK : MapOver yK PK' PK) (hK : aK.hom ≫ e.hom = e'.hom) :
    framePoint r₀ hδ' e' ≫ aK.hom =
      algHomEquivSpec (diskPuncturedChange r₀.torsor hg).toAlgHom ≫ framePoint r₀ hδ e := by
  refine e.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hK, framePoint_hom, framePoint_hom, ← Category.assoc,
      ← algHomEquivSpec_comp]
    exact congrArg (fun m => algHomEquivSpec m ≫ r₀.point)
      (AlgHom.ext fun a => (diskPuncturedChange_frameHom r₀.torsor hg a).symm)
  · rw [Category.assoc, Category.assoc, aK.isPullback.w, ← Category.assoc, framePoint_proj,
      framePoint_proj, Category.assoc, ← hyK, ← Category.assoc, ← Category.assoc,
      ← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    exact congrArg (fun m => algHomEquivSpec m ≫ jK)
      (AlgHom.ext fun b => ((diskPuncturedChange r₀.torsor hg).map_algebraMap b).symm)

/-- **Lattices are natural.** -/
theorem IsTorsorLattice.push [IsIso j] (hc : FDComod.IsComatrix (k := k) c)
    (hy : algHomEquivSpec (discHom (paramTuple_comp hg)) ≫ j = j' ≫ y)
    (hyK : algHomEquivSpec (puncturedHom (paramTuple_comp hg)) ≫ jK = jK' ≫ yK)
    (a : MapOver y Q' Q) (aK : MapOver yK PK' PK) (hK : aK.hom ≫ e.hom = e'.hom)
    (hq : q'.hom ≫ a.hom = aK.hom ≫ q.hom)
    {Λ : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)}
    {Λ' : Submodule (discRing (paramTuple x f')) (DiskRows n r₀.torsor f')}
    (h : IsTorsorLattice r₀ hδ e c q j Λ) (h' : IsTorsorLattice r₀ hδ' e' c q' j' Λ') :
    pushLattice r₀.torsor hg Λ = Λ' := by
  obtain ⟨r, v, hv, rfl⟩ := h
  obtain ⟨r', v', hv', rfl⟩ := h'
  obtain ⟨G₀, hG₀⟩ := r.exists_hom r' a hy
  have := r.isIso_point
  have sq : v'.toAlgHom.comp G₀.toAlgHom =
      (diskPuncturedChange r₀.torsor hg).toAlgHom.comp v.toAlgHom := by
    refine algHomEquivSpec.injective ((cancel_mono r.point).1 ?_)
    rw [algHomEquivSpec_comp, algHomEquivSpec_comp, Category.assoc, Category.assoc, hG₀, hv,
      ← Category.assoc, hv', ← Category.assoc, ← framePoint_comp hg hyK aK hK, Category.assoc,
      Category.assoc, hq]
  let _ : Algebra (discRing (paramTuple x f)) (discRing (paramTuple x f')) :=
    (discHom (paramTuple_comp hg)).toRingHom.toAlgebra
  exact (BeilinsonDrinfeldGrassmannian.rowsImage_eq_span hc (fun _ => rfl) v v' G₀ (diskPuncturedChange r₀.torsor hg)
    fun a => DFunLike.congr_fun sq a).symm

end Push

/-- **The lattice is unique.** -/
theorem IsTorsorLattice.unique [IsIso j]
    {Λ Λ' : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)}
    (hc : FDComod.IsComatrix (k := k) c) (h : IsTorsorLattice r₀ hδ e c q j Λ)
    (h' : IsTorsorLattice r₀ hδ e c q j Λ') : Λ = Λ' := by
  have e₁ := h.push (g := AlgHom.id k A) (AlgHom.id_comp f) (y := 𝟙 Y) (yK := 𝟙 YK) hc
    (by rw [discHom_id, algHomEquivSpec_id]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (by rw [puncturedHom_id, algHomEquivSpec_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
    (MapOver.idMap Q rfl) (MapOver.idMap PK rfl) (Category.id_comp _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) h'
  exact (pushLattice_id rfl _ Λ).symm.trans e₁

section Compare

variable {Q' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {q' : MapOver ι PK Q'}
  {Λ Λ' : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)}

/-- **A torsor is determined by its lattice.** -/
theorem IsTorsorLattice.exists_hom [IsIso j] [IsIso jK] (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hinj : Function.Injective
      (algebraMap (discRing (paramTuple x f)) (puncturedRing (paramTuple x f))))
    (h : IsTorsorLattice r₀ hδ e c q j Λ) (h' : IsTorsorLattice r₀ hδ e c q' j Λ') (hle : Λ ≤ Λ') :
    ∃ m : MapOver (𝟙 Y) Q' Q, q'.hom ≫ m.hom = q.hom := by
  obtain ⟨r, v, hv, rfl⟩ := h
  obtain ⟨r', v', hv', rfl⟩ := h'
  obtain ⟨m₀, hm₀⟩ := v.exists_hom_of_rowsImage_le hinj hc htop v' hle
  obtain ⟨m, hm⟩ := r.exists_mapOver r' m₀ (f := 𝟙 Y)
    (by rw [algHomEquivSpec_id]; exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have := (exists_frame r₀ hδ e).1
  refine ⟨m, (cancel_epi (framePoint r₀ hδ e)).1 ?_⟩
  rw [← hv, ← Category.assoc, ← hv', Category.assoc, ← hm, ← Category.assoc,
    ← algHomEquivSpec_comp, hm₀]

variable {B : Type u} [CommRing B] [Algebra k B] [Algebra (discRing (paramTuple x f)) B]
  [Algebra B (puncturedRing (paramTuple x f))] [IsScalarTower k (discRing (paramTuple x f)) B]
  [IsScalarTower k B (puncturedRing (paramTuple x f))]
  [IsScalarTower (discRing (paramTuple x f)) B (puncturedRing (paramTuple x f))]
  {YB : Over (Spec (CommRingCat.of k))} {ιB : YB ⟶ Y} {κ : YK ⟶ YB}
  {jB : (Spec (.of B)).asOver (Spec (.of k)) ⟶ YB}
  {QB : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) YB}
  (b : MapOver ιB QB Q) (qB : MapOver κ PK QB) (hb : qB.hom ≫ b.hom = q.hom)
  (hιB : algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) B) ≫ j = jB ≫ ιB)
  (hκ : algHomEquivSpec (IsScalarTower.toAlgHom k B (puncturedRing (paramTuple x f))) ≫ jB =
    jK ≫ κ)
  {J : Ideal (discRing (paramTuple x f))}

include hb hιB hκ in
omit [IsScalarTower (discRing (paramTuple x f)) B (puncturedRing (paramTuple x f))] in
/-- The affine form of a torsor with frame and its restriction to a partly punctured disc. -/
theorem exists_partialFrame [IsIso j] [IsIso jB] [IsIso jK] (r : AffineRestriction Q j)
    (v : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) r.torsor (diskPunctured r₀.torsor f))
    (hv : algHomEquivSpec v.toAlgHom ≫ r.point = framePoint r₀ hδ e ≫ q.hom) :
    ∃ (rB : AffineRestriction QB jB)
      (vB : AffineTorsor.Hom (IsScalarTower.toAlgHom k B (puncturedRing (paramTuple x f)))
        rB.torsor (diskPunctured r₀.torsor f))
      (u : AffineTorsor.Hom (IsScalarTower.toAlgHom k (discRing (paramTuple x f)) B)
        r.torsor rB.torsor),
      algHomEquivSpec vB.toAlgHom ≫ rB.point = framePoint r₀ hδ e ≫ qB.hom ∧
      algHomEquivSpec u.toAlgHom ≫ r.point = rB.point ≫ b.hom ∧
      ∀ a, vB.toAlgHom (u.toAlgHom a) = v.toAlgHom a := by
  obtain ⟨rB⟩ := exists_affineRestriction QB jB
  obtain ⟨rK⟩ := exists_affineRestriction PK jK
  obtain ⟨G, hG⟩ := (exists_frame r₀ hδ e).2 rK
  obtain ⟨w, hw⟩ := rB.exists_hom rK qB hκ
  obtain ⟨u, hu⟩ := r.exists_hom rB b hιB
  have hid : ∀ b : puncturedRing (paramTuple x f), AlgHom.id k _ b = b := fun _ => rfl
  let vB : AffineTorsor.Hom (IsScalarTower.toAlgHom k B (puncturedRing (paramTuple x f)))
      rB.torsor (diskPunctured r₀.torsor f) := (G.inv hid).comp w fun _ => rfl
  have hvB : algHomEquivSpec vB.toAlgHom ≫ rB.point = framePoint r₀ hδ e ≫ qB.hom := by
    show algHomEquivSpec ((G.inv hid).toAlgHom.comp w.toAlgHom) ≫ rB.point = _
    rw [algHomEquivSpec_comp, Category.assoc, hw, ← hG, ← Category.assoc, ← Category.assoc,
      ← algHomEquivSpec_comp]
    refine congrArg (· ≫ qB.hom) ((congrArg (fun m => algHomEquivSpec m ≫ _) ?_).trans
      ((congrArg (· ≫ _) algHomEquivSpec_id).trans (Category.id_comp _)))
    exact AlgHom.ext fun a => AffineTorsor.Hom.inv_apply_apply hid G a
  refine ⟨rB, vB, u, hvB, hu, fun a => DFunLike.congr_fun (f := vB.toAlgHom.comp u.toAlgHom)
    (algHomEquivSpec.injective ?_) a⟩
  have := r.isIso_point
  refine (cancel_mono r.point).1 ?_
  rw [algHomEquivSpec_comp, Category.assoc, hu, ← Category.assoc, hvB, Category.assoc, hb, hv]

include hb hιB hκ in
/-- **Torsors that agree on the partly punctured disc have lattices in each other up to powers
of the ideal.** -/
theorem IsTorsorLattice.exists_pow_smul_le [IsIso j] [IsIso jB] [IsIso jK]
    (hc : FDComod.IsComatrix (k := k) c) (hJ : J.FG)
    (hpow : ∀ t ∈ J, ∀ s : B, ∃ (N : ℕ) (a : discRing (paramTuple x f)),
      algebraMap _ B t ^ N * s = algebraMap _ B a)
    (b' : MapOver ιB QB Q') (hb' : qB.hom ≫ b'.hom = q'.hom)
    (h : IsTorsorLattice r₀ hδ e c q j Λ) (h' : IsTorsorLattice r₀ hδ e c q' j Λ') :
    ∃ p, J ^ p • Λ' ≤ Λ := by
  obtain ⟨r, v, hv, rfl⟩ := h
  obtain ⟨r', v', hv', rfl⟩ := h'
  obtain ⟨rB, vB, u, hvB, -, hvu⟩ := exists_partialFrame b qB hb hιB hκ r v hv
  obtain ⟨u', hu'⟩ := r'.exists_hom rB b' hιB
  let _ : Algebra B (diskPunctured r₀.torsor f).A :=
    ((algebraMap (puncturedRing (paramTuple x f)) (diskPunctured r₀.torsor f).A).comp
      (algebraMap B (puncturedRing (paramTuple x f)))).toAlgebra
  have : IsScalarTower B (puncturedRing (paramTuple x f)) (diskPunctured r₀.torsor f).A :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (discRing (paramTuple x f)) B (diskPunctured r₀.torsor f).A :=
    .of_algebraMap_eq fun s => congrArg (algebraMap _ (diskPunctured r₀.torsor f).A)
      (IsScalarTower.algebraMap_apply (discRing (paramTuple x f)) B
        (puncturedRing (paramTuple x f)) s)
  refine AffineTorsor.Hom.exists_pow_smul_rowsImage_le_of_restrict v v' vB u hvu hc hJ hpow u'
    fun a => DFunLike.congr_fun (f := vB.toAlgHom.comp u'.toAlgHom) (algHomEquivSpec.injective ?_) a
  have := r'.isIso_point
  refine (cancel_mono r'.point).1 ?_
  rw [algHomEquivSpec_comp, Category.assoc, hu', ← Category.assoc, hvB, Category.assoc, hb', hv']

include hb hιB hκ in
/-- **A torsor whose lattice a power of the ideal moves into that of another restricts to the
restriction of that one.** -/
theorem IsTorsorLattice.exists_restrict [IsIso j] [IsIso jB] [IsIso jK]
    (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    (hBK : Function.Injective (algebraMap B (puncturedRing (paramTuple x f))))
    (hJ : J.map (algebraMap (discRing (paramTuple x f)) B) = ⊤)
    (h : IsTorsorLattice r₀ hδ e c q j Λ) (h' : IsTorsorLattice r₀ hδ e c q' j Λ') {p : ℕ}
    (hle : J ^ p • Λ' ≤ Λ) :
    ∃ b' : MapOver ιB QB Q', qB.hom ≫ b'.hom = q'.hom := by
  obtain ⟨r, v, hv, rfl⟩ := h
  obtain ⟨r', v', hv', rfl⟩ := h'
  obtain ⟨rB, vB, u, hvB, -, hvu⟩ := exists_partialFrame b qB hb hιB hκ r v hv
  let _ : Algebra B (diskPunctured r₀.torsor f).A :=
    ((algebraMap (puncturedRing (paramTuple x f)) (diskPunctured r₀.torsor f).A).comp
      (algebraMap B (puncturedRing (paramTuple x f)))).toAlgebra
  have : IsScalarTower B (puncturedRing (paramTuple x f)) (diskPunctured r₀.torsor f).A :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (discRing (paramTuple x f)) B (diskPunctured r₀.torsor f).A :=
    .of_algebraMap_eq fun s => congrArg (algebraMap _ (diskPunctured r₀.torsor f).A)
      (IsScalarTower.algebraMap_apply (discRing (paramTuple x f)) B
        (puncturedRing (paramTuple x f)) s)
  obtain ⟨u', hu'⟩ := AffineTorsor.Hom.exists_restrict_of_pow_smul_rowsImage_le v v' vB u hvu hc
    htop hBK hJ hle
  obtain ⟨b', hb'⟩ := r'.exists_mapOver rB u' hιB
  have := (exists_frame r₀ hδ e).1
  refine ⟨b', (cancel_epi (framePoint r₀ hδ e)).1 ?_⟩
  rw [← hv', ← Category.assoc, ← hvB, Category.assoc, ← hb', ← Category.assoc,
    ← algHomEquivSpec_comp]
  exact congrArg (fun m => algHomEquivSpec m ≫ r'.point) (AlgHom.ext fun a => hu' a)

end Compare

variable (r₀ hδ e)

/-- **Every lattice is that of a torsor.** -/
theorem exists_torsor_of_isDiskLattice [Algebra.FiniteType k H] [IsIso j] [IsIso jK]
    (hι : algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) ≫ j = jK ≫ ι)
    {Λ : Submodule (discRing (paramTuple x f)) (DiskRows n r₀.torsor f)}
    (h : IsDiskLattice r₀.torsor c Λ) :
    ∃ (Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y) (q : MapOver ι PK Q),
      IsTorsorLattice r₀ hδ e c q j Λ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨W, v, rfl⟩ := h
  obtain ⟨Q, r, rfl⟩ := exists_affineRestriction_torsor_eq (j := j) W
  obtain ⟨rK⟩ := exists_affineRestriction PK jK
  obtain ⟨G, hG⟩ := (exists_frame r₀ hδ e).2 rK
  obtain ⟨q, hq⟩ := r.exists_mapOver rK
    (G.comp v (χ := IsScalarTower.toAlgHom k (discRing (paramTuple x f))
      (puncturedRing (paramTuple x f))) fun _ => rfl) hι
  refine ⟨Q, q, r, v, ?_, rfl⟩
  have := rK.isIso_point
  have := (exists_frame r₀ hδ e).1
  have : IsIso (algHomEquivSpec G.toAlgHom) := IsIso.of_isIso_fac_right hG
  refine (cancel_epi (algHomEquivSpec G.toAlgHom)).1 ?_
  rw [← Category.assoc, ← algHomEquivSpec_comp, ← Category.assoc, hG]
  exact hq

end LanglandsTheory.Hecke
