/-
Cubes of circles whose circles partition the points alike.
-/
import Canon.Lemmas.KhovanovR3.TrianglePair
import Canon.Lemmas.Khovanov.CurlCube

/-!
# Moves of cubes of circles depend only on the partitions of the points

The conditions that make a cube of circles a face, a curl, a bigon or a side of a triangle pair
only ask which points lie on one circle.  So they carry over to cubes with other names for the
circles.

## Main results

* `KhovanovB.CubeFace.IsFace.congr_kernel`, `KhovanovB.CubeFace.IsCurl.congr_kernel`,
  `ReidemeisterII.IsBigon.congr_kernel`, `KhovanovR3.IsTrianglePair.congr_kernel`.
-/

open Function KhovanovB.CubeCommutes

section Kernel

variable {X A B A₁ B₁ : Type*}

/-- Refining only asks which points lie on one circle. -/
theorem KhovanovB.CubeCommutes.Refines.congr_kernel {f : X → A} {g : X → B} {f₁ : X → A₁}
    {g₁ : X → B₁} {p q : X} (hf : ∀ x y, f x = f y ↔ f₁ x = f₁ y)
    (hg : ∀ x y, g x = g y ↔ g₁ x = g₁ y) (h : Refines f g p q) : Refines f₁ g₁ p q :=
  ⟨fun e => h.1 ((hf p q).2 e), (hg p q).1 h.2.1, fun u v => by
    rw [← hg, ← hf u v, ← hf u p, ← hf u q, ← hf v p, ← hf v q]
    exact h.2.2 u v⟩

/-- Merging or splitting only asks which points lie on one circle. -/
theorem KhovanovB.CubeCommutes.MergeOrSplit.congr_kernel {f : X → A} {g : X → B} {f₁ : X → A₁}
    {g₁ : X → B₁} {p q : X} (hf : ∀ x y, f x = f y ↔ f₁ x = f₁ y)
    (hg : ∀ x y, g x = g y ↔ g₁ x = g₁ y) (h : MergeOrSplit f g p q) :
    MergeOrSplit f₁ g₁ p q :=
  h.imp (Refines.congr_kernel hf hg) (Refines.congr_kernel hg hf)

variable {Y X' : Type*}

/-- Matching along common points only asks which points lie on one circle. -/
theorem KhovanovR3.Matches.congr_kernel {φ : Y → X} {φ' : Y → X'} {f : X → A} {f' : X' → B}
    {f₁ : X → A₁} {f₁' : X' → B₁} (hf : ∀ x y, f x = f y ↔ f₁ x = f₁ y)
    (hf' : ∀ x y, f' x = f' y ↔ f₁' x = f₁' y) (h : KhovanovR3.Matches φ φ' f f') :
    KhovanovR3.Matches φ φ' f₁ f₁' :=
  ⟨fun x => (h.cover x).imp fun _ hy => (hf _ _).1 hy,
    fun x => (h.cover' x).imp fun _ hy => (hf' _ _).1 hy,
    fun y₁ y₂ => by rw [← hf, ← hf', h.iff]⟩

end Kernel

section Cubes

variable {ι ι' X X' : Type*} [DecidableEq ι] [DecidableEq ι']
  {C C₁ : (ι → Bool) → Type*} {C' C₁' : (ι' → Bool) → Type*}
  {circ : ∀ s, X → C s} {circ₁ : ∀ s, X → C₁ s} {circ' : ∀ s, X' → C' s}
  {circ₁' : ∀ s, X' → C₁' s} {p q : ι → X} {p' q' : ι' → X'}

open KhovanovB.CubeFace

/-- Being a face only asks which points lie on one circle. -/
theorem KhovanovB.CubeFace.IsFace.congr_kernel {j : ι → ι'}
    {ext : (ι → Bool) → ι' → Bool} {φ : X → X'} {O : Set X'}
    (hk : ∀ s x y, circ s x = circ s y ↔ circ₁ s x = circ₁ s y)
    (hk' : ∀ s x y, circ' s x = circ' s y ↔ circ₁' s x = circ₁' s y)
    (hs : ∀ s, Surjective (circ₁ s)) (hs' : ∀ s, Surjective (circ₁' s))
    (h : IsFace circ p q circ' p' q' j ext φ O) :
    IsFace circ₁ p q circ₁' p' q' j ext φ O :=
  { surj := hs
    surj' := fun s => hs' _
    inj := h.inj
    ext_apply := h.ext_apply
    ext_update := h.ext_update
    ext_off := h.ext_off
    iff := fun s x y => by rw [← hk', ← hk, h.iff]
    cover := fun s x' hx => (h.cover s x' hx).imp fun _ hy => (hk' _ _ _).1 hy
    spect := fun s w hw y => by rw [← hk', h.spect s w hw y]
    notMem := h.notMem
    marked := fun s c => (h.marked s c).imp
      (fun hp => ⟨(hk' _ _ _).1 hp.1, (hk' _ _ _).1 hp.2⟩)
      fun hp => ⟨(hk' _ _ _).1 hp.1, (hk' _ _ _).1 hp.2⟩ }

/-- Being a curl only asks which points lie on one circle. -/
theorem KhovanovB.CubeFace.IsCurl.congr_kernel {j : ι → ι'} {κ : ι'}
    {ext : Bool → (ι → Bool) → ι' → Bool} {φ : X → X'} {W : Set X'} {Z : X'} {b : Bool}
    (hk : ∀ s x y, circ s x = circ s y ↔ circ₁ s x = circ₁ s y)
    (hk' : ∀ s x y, circ' s x = circ' s y ↔ circ₁' s x = circ₁' s y)
    (hs : ∀ s, Surjective (circ₁ s)) (hs' : ∀ s, Surjective (circ₁' s))
    (h : IsCurl circ p q circ' p' q' j κ ext φ W Z b) :
    IsCurl circ₁ p q circ₁' p' q' j κ ext φ W Z b :=
  { face := h.face.congr_kernel hk hk' hs hs'
    ext_κ := h.ext_κ
    ext_j := h.ext_j
    cases := h.cases
    surj' := fun s => hs' _
    nonempty := h.nonempty
    Z_notMem := h.Z_notMem
    notMem := h.notMem
    small := fun s w hw y => by rw [← hk', h.small s w hw y]
    pq_κ := h.pq_κ
    pq_other := h.pq_other }

/-- Being a bigon only asks which points lie on one circle. -/
theorem ReidemeisterII.IsBigon.congr_kernel {a b : ι} {W : Set X} {A B : X}
    (hk : ∀ s x y, circ s x = circ s y ↔ circ₁ s x = circ₁ s y)
    (hs : ∀ s, Surjective (circ₁ s)) (h : ReidemeisterII.IsBigon circ p q a b W A B) :
    ReidemeisterII.IsBigon circ₁ p q a b W A B :=
  { surj := hs
    ne := h.ne
    nonempty := h.nonempty
    A_notMem := h.A_notMem
    B_notMem := h.B_notMem
    small := fun s ha hb x hx y => by rw [← hk, h.small s ha hb x hx y]
    same_b := fun s ha hb x hx y hy => by rw [← hk, ← hk, h.same_b s ha hb x hx y hy]
    absorb_b := fun s ha hb w hw => (hk _ _ _).1 (h.absorb_b s ha hb w hw)
    same_a := fun s ha hb x hx y hy => by rw [← hk, ← hk, h.same_a s ha hb x hx y hy]
    absorb_a := fun s ha hb w hw => (hk _ _ _).1 (h.absorb_a s ha hb w hw)
    pq_other := h.pq_other
    pq_a := h.pq_a
    pq_b := h.pq_b }

/-- Having a triangle only asks which points lie on one circle. -/
theorem KhovanovR3.IsTriangleCube.congr_kernel {k₁ k₂ k₃ : ι} {b₃ : Bool} {W : Set X}
    (hk : ∀ s x y, circ s x = circ s y ↔ circ₁ s x = circ₁ s y)
    (hs : ∀ s, Surjective (circ₁ s))
    (h : KhovanovR3.IsTriangleCube circ p q k₁ k₂ k₃ b₃ W) :
    KhovanovR3.IsTriangleCube circ₁ p q k₁ k₂ k₃ b₃ W :=
  { surj := hs
    ne₁₂ := h.ne₁₂
    ne₁₃ := h.ne₁₃
    ne₂₃ := h.ne₂₃
    nonempty := h.nonempty
    small := fun s h1 h2 h3 w hw y => by rw [← hk, h.small s h1 h2 h3 w hw y]
    pq₁ := h.pq₁
    pq₂ := h.pq₂
    pq₃ := h.pq₃
    pq_other := h.pq_other
    ms := fun s c hc => (h.ms s c hc).congr_kernel (hk s) (hk _) }

/-- Being the two sides of a triangle move only asks which points lie on one circle. -/
theorem KhovanovR3.IsTrianglePair.congr_kernel {Y : Type*} {D D₁ : (ι → Bool) → Type*}
    {circD : ∀ s, X' → D s} {circD₁ : ∀ s, X' → D₁ s} {pD qD : ι → X'} {k₁ k₂ k₃ : ι}
    {b₃ : Bool} {W : Set X} {W' : Set X'} {φ : Y → X} {φ' : Y → X'}
    (hk : ∀ s x y, circ s x = circ s y ↔ circ₁ s x = circ₁ s y)
    (hk' : ∀ s x y, circD s x = circD s y ↔ circD₁ s x = circD₁ s y)
    (hs : ∀ s, Surjective (circ₁ s)) (hs' : ∀ s, Surjective (circD₁ s))
    (h : KhovanovR3.IsTrianglePair circ p q circD pD qD k₁ k₂ k₃ b₃ W W' φ φ') :
    KhovanovR3.IsTrianglePair circ₁ p q circD₁ pD qD k₁ k₂ k₃ b₃ W W' φ φ' :=
  { tri := h.tri.congr_kernel hk hs
    tri' := h.tri'.congr_kernel hk' hs'
    notMem := h.notMem
    notMem' := h.notMem'
    surj := h.surj
    surj' := h.surj'
    kept := fun s h1 h2 h3 => (h.kept s h1 h2 h3).congr_kernel (hk _) (hk' _)
    layer := fun s h3 => (h.layer s h3).congr_kernel (hk _) (hk' _) }

end Cubes
